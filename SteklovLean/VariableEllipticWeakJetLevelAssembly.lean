module

public import SteklovLean.VariableEllipticWeakArbitraryCycle
public import SteklovLean.VariableEllipticWeakJetLevel
public import SteklovLean.VariableEllipticCutoffSource
public import SteklovLean.VariableEllipticCutoffSourceExpression
public import SteklovLean.VariableEllipticPlateauEquation
public import SteklovLean.ConformalMetricPatching

@[expose] public section

/-!
# Assemble one complete finite weak-jet level

This module separates the two cutoffs needed by an honest interior bootstrap.
`PatchData.η` is the outer cutoff used by the difference-quotient estimate and
is one on the current local domain.  The cutoff supplied to `exists_step` is
supported in that domain and globalizes the successor states.

Every parent state carries its own equation jets.  This is necessary after
relocalization: multiplying a differentiated solution by a cutoff changes its
right-hand side, so different parent words need not share a global source
jet.  The theorem chooses the analytic gain for every member of the finite
level and packages all resulting columns into one `Level.Step`.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticWeakJetLevelAssembly

open WeakDeriv PlaneDifferenceIntegration VariableEllipticWeakDivergence
open VariableEllipticSourceExpression WeakSmoothLinearExpression
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticDifferentiatedWeakEquation

set_option autoImplicit false

abbrev Plane := ℝ × ℝ

/-- Extend one load jet by the derivatives of a distinguished top word. -/
def finiteLoadExtension
    (loadJet : List (Fin 2) → Plane → ℝ)
    (topDirections : List (Fin 2))
    (next : Fin 2 → Plane → ℝ) : List (Fin 2) → Plane → ℝ
  | [] => loadJet []
  | q :: directions =>
      if directions = topDirections then next q else loadJet (q :: directions)

/-- Extend a gradient jet by reading its top slice and the following slice
from one complete finite H² level. -/
def finiteGradientExtension
    {m : ℕ} (w : Fin 2 → Plane)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (level : Level volume w m) : Fin 2 → List (Fin 2) → Plane → ℝ :=
  fun j directions ↦
    if htop : directions.length = m then
      (level.state ⟨directions, htop⟩).gradient j
    else
      match directions with
      | [] => gradientJet j []
      | q :: tail =>
          if htail : tail.length = m then
            (level.state ⟨tail, htail⟩).hessian j q
          else gradientJet j (q :: tail)

@[simp] theorem finiteLoadExtension_top
    (loadJet : List (Fin 2) → Plane → ℝ)
    (topDirections : List (Fin 2))
    (next : Fin 2 → Plane → ℝ) (q : Fin 2) :
    finiteLoadExtension loadJet topDirections next (q :: topDirections) =
      next q := by
  simp [finiteLoadExtension]

/-- Extending a load jet by its own canonical next slots changes nothing. -/
@[simp] theorem finiteLoadExtension_self
    (loadJet : List (Fin 2) → Plane → ℝ)
    (topDirections : List (Fin 2)) :
    finiteLoadExtension loadJet topDirections
      (fun q ↦ loadJet (q :: topDirections)) = loadJet := by
  funext directions
  cases directions with
  | nil => rfl
  | cons q tail =>
      by_cases htail : tail = topDirections
      · subst tail
        simp [finiteLoadExtension]
      · simp [finiteLoadExtension, htail]

theorem finiteLoadExtension_of_length_le
    (loadJet : List (Fin 2) → Plane → ℝ)
    (topDirections : List (Fin 2))
    (next : Fin 2 → Plane → ℝ) (directions : List (Fin 2))
    (hlength : directions.length ≤ topDirections.length) :
    finiteLoadExtension loadJet topDirections next directions =
      loadJet directions := by
  cases directions with
  | nil => rfl
  | cons q tail =>
      simp only [finiteLoadExtension]
      split
      · rename_i heq
        subst tail
        simp at hlength
      · rfl

@[simp] theorem finiteGradientExtension_top
    {m : ℕ} (w : Fin 2 → Plane)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (level : Level volume w m) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length = m) :
    finiteGradientExtension w gradientJet level j directions =
      (level.state ⟨directions, hlength⟩).gradient j := by
  simp [finiteGradientExtension, hlength]

@[simp] theorem finiteGradientExtension_next_top
    {m : ℕ} (w : Fin 2 → Plane)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (level : Level volume w m) (j q : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length = m) :
    finiteGradientExtension w gradientJet level j (q :: directions) =
      (level.state ⟨directions, hlength⟩).hessian j q := by
  simp [finiteGradientExtension, hlength]

theorem finiteGradientExtension_of_length_lt
    {m : ℕ} (w : Fin 2 → Plane)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (level : Level volume w m) (j : Fin 2)
    (directions : List (Fin 2)) (hlength : directions.length < m) :
    finiteGradientExtension w gradientJet level j directions =
      gradientJet j directions := by
  cases directions with
  | nil =>
      have hm : (0 : ℕ) ≠ m := by omega
      simp [finiteGradientExtension, hm]
  | cons q tail =>
      simp only [List.length_cons] at hlength
      have htop : tail.length + 1 ≠ m := by omega
      have htail : tail.length ≠ m := by omega
      simp [finiteGradientExtension, htop, htail]

/-- Reindex the two immediate children of one fixed parent as a level of
relative order one.  This is the correct level for a source cycle whose
internal differentiation word was reset to `[]` after localization. -/
def oneDirectionChildLevel
    {n : ℕ} (w : Fin 2 → Plane)
    {level : Level volume w n} {U : Set Plane}
    (step : Level.Step volume w level U) (word : DirectionWord n) :
    Level volume w 1 where
  state child := (step.succ volume w).state
    (DirectionWord.cons (DirectionWord.head child) word)

/-- Reindex the complete relative descendant tree above a fixed global word.
The relative word is prepended because all direction words are newest-first. -/
def descendantLevel
    {n r : ℕ} (w : Fin 2 → Plane)
    (level : Level volume w (n + r)) (word : DirectionWord n) :
    Level volume w r where
  state relative := level.state (DirectionWord.appendTo relative word)

/-- Restrict a global analytic step to the relative descendant tree above a
fixed word.  Unlike `relativeStepOfSuccessorStep`, this works at every finite
relative depth and is therefore suitable for the arbitrary-depth tower. -/
def descendantStep
    {n r : ℕ} {V : Set Plane} (w : Fin 2 → Plane)
    {level : Level volume w (n + r)}
    (step : Level.Step volume w level V) (word : DirectionWord n) :
    Level.Step volume w (descendantLevel w level word) V where
  cutoff := step.cutoff
  cutoff_smooth := step.cutoff_smooth
  cutoff_compact := step.cutoff_compact
  cutoff_support := step.cutoff_support
  data := fun relative k ↦
    step.data (DirectionWord.appendTo relative word) k

/-- Reindexing commutes with one genuine analytic successor.  Consequently a
global chain of steps induces, for every fixed parent word, the exact local
gradient tower required by the depth-consuming source transition. -/
theorem descendantStep_succ
    {n r : ℕ} {V : Set Plane} (w : Fin 2 → Plane)
    {level : Level volume w (n + r)}
    (step : Level.Step volume w level V) (word : DirectionWord n) :
    (descendantStep w step word).succ volume w =
      descendantLevel (n := n) (r := r + 1) w
        (step.succ volume w) word := by
  apply Level.ext
  funext child
  simp only [descendantLevel, descendantStep, Level.Step.succ]
  rw [DirectionWord.appendTo_head_tail]
  rw [DirectionWord.head_cons, DirectionWord.tail_cons]

/-- The former one-direction reindexing is the depth-one instance of the
general descendant-level construction. -/
theorem descendantLevel_one_eq_oneDirectionChildLevel
    {n : ℕ} (w : Fin 2 → Plane)
    {level : Level volume w n} {U : Set Plane}
    (step : Level.Step volume w level U) (word : DirectionWord n) :
    descendantLevel w (step.succ volume w) word =
      oneDirectionChildLevel w step word := by
  apply Level.ext
  funext child
  have hindex : DirectionWord.appendTo child word =
      DirectionWord.cons (DirectionWord.head child) word := by
    rw [DirectionWord.appendTo_head_tail, DirectionWord.appendTo_zero]
  exact congrArg (step.succ volume w).state hindex

/-- Restrict one global successor step to the two immediate children of a
fixed parent word.  The cutoff is unchanged and every local third column is
read from the corresponding word of the global step. -/
def relativeStepOfSuccessorStep
    {n : ℕ} {U V : Set Plane} (w : Fin 2 → Plane)
    {level : Level volume w n}
    (step : Level.Step volume w level U)
    (nextStep : Level.Step volume w (step.succ volume w) V)
    (word : DirectionWord n) :
    Level.Step volume w (oneDirectionChildLevel w step word) V where
  cutoff := nextStep.cutoff
  cutoff_smooth := nextStep.cutoff_smooth
  cutoff_compact := nextStep.cutoff_compact
  cutoff_support := nextStep.cutoff_support
  data := fun child k ↦
    nextStep.data (DirectionWord.cons (DirectionWord.head child) word) k

/-- Raw load jet through relative order two.  The first index is newest, so
`[q, k]` is the `q`-derivative of the first derivative in direction `k`. -/
def secondLoadJet
    (r : Plane → ℝ) (R : Fin 2 → Plane → ℝ)
    (S : Fin 2 → Fin 2 → Plane → ℝ) : List (Fin 2) → Plane → ℝ
  | [] => r
  | [k] => R k
  | q :: k :: _ => S k q

/-- Raw gradient jet through relative order two, read from a global H² state
and its two local third-derivative columns. -/
def localThirdGradientJet
    {w : Fin 2 → Plane} (state : GlobalWeakH2State volume w)
    {U : Set Plane}
    (columns : ∀ k, GlobalWeakH2State.LocalThirdColumn volume w state k U) :
    Fin 2 → List (Fin 2) → Plane → ℝ
  | j, [] => state.gradient j
  | j, [k] => state.hessian j k
  | j, q :: k :: _ => (columns k).third j q

/-- A finite local load jet with weak graphs through one explicit depth. -/
structure FiniteLoadJetData
    (m : ℕ) (w : Fin 2 → Plane) (U : Set Plane) where
  jet : List (Fin 2) → Plane → ℝ
  weak : ∀ q atomDirections,
    atomDirections.length ≤ m →
    HasWeakLineDerivAtOnLocallyL2 volume
      (jet atomDirections) (jet (q :: atomDirections)) (w q) U

namespace FiniteLoadJetData

/-- Restrict all finite load graphs to a smaller local domain. -/
def restrict
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    (data : FiniteLoadJetData m w U) (hVU : V ⊆ U) :
    FiniteLoadJetData m w V where
  jet := data.jet
  weak := fun q atomDirections hlength ↦
    (data.weak q atomDirections hlength).restrict hVU

/-- Forget excess finite load depth. -/
def mono
    {m r : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    (data : FiniteLoadJetData m w U) (hrm : r ≤ m) :
    FiniteLoadJetData r w U where
  jet := data.jet
  weak := fun q atomDirections hlength ↦
    data.weak q atomDirections (hlength.trans hrm)

end FiniteLoadJetData

/-- A finite local gradient jet based at one global H² state.  Its first two
slots are fixed globally; only the higher weak graphs are local. -/
structure FiniteGradientJetData
    (m : ℕ) (w : Fin 2 → Plane)
    (state : GlobalWeakH2State volume w) (U : Set Plane) where
  jet : Fin 2 → List (Fin 2) → Plane → ℝ
  gradient_eq : ∀ j, jet j [] = state.gradient j
  hessian_eq : ∀ j i, jet j [i] = state.hessian j i
  weak : ∀ q j atomDirections,
    atomDirections.length ≤ m →
    HasWeakLineDerivAtOnLocallyL2 volume
      (jet j atomDirections) (jet j (q :: atomDirections)) (w q) U

namespace FiniteGradientJetData

/-- Restrict all finite gradient graphs to a smaller local domain. -/
def restrict
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U) (hVU : V ⊆ U) :
    FiniteGradientJetData m w state V where
  jet := data.jet
  gradient_eq := data.gradient_eq
  hessian_eq := data.hessian_eq
  weak := fun q j atomDirections hlength ↦
    (data.weak q j atomDirections hlength).restrict hVU

/-- Add only the genuinely new derivative layer to a finite gradient jet.
All previously chosen representatives, in particular `[]` and `[i]`, are
preserved globally. -/
def extend
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U)
    (topState : DirectionWord (m + 1) → GlobalWeakH2State volume w) :
    Fin 2 → List (Fin 2) → Plane → ℝ :=
  fun j directions ↦ match directions with
    | [] => data.jet j []
    | q :: tail =>
        if htail : tail.length = m + 1 then
          (topState ⟨tail, htail⟩).hessian j q
        else data.jet j (q :: tail)

theorem extend_of_length_le
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U)
    (topState : DirectionWord (m + 1) → GlobalWeakH2State volume w)
    (j : Fin 2) (directions : List (Fin 2))
    (hlength : directions.length ≤ m + 1) :
    extend data topState j directions = data.jet j directions := by
  cases directions with
  | nil => rfl
  | cons q tail =>
      simp only [List.length_cons] at hlength
      have htail : tail.length ≠ m + 1 := by omega
      simp [extend, htail]

@[simp] theorem extend_next_top
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U)
    (topState : DirectionWord (m + 1) → GlobalWeakH2State volume w)
    (j q : Fin 2) (directions : List (Fin 2))
    (hlength : directions.length = m + 1) :
    extend data topState j (q :: directions) =
      (topState ⟨directions, hlength⟩).hessian j q := by
  simp [extend, hlength]

/-- The global H² state itself is the finite gradient jet of depth zero. -/
def base
    {U : Set Plane} {w : Fin 2 → Plane}
    (state : GlobalWeakH2State volume w) :
    FiniteGradientJetData 0 w state U where
  jet := fun j directions ↦ match directions with
    | [] => state.gradient j
    | [i] => state.hessian j i
    | _ => 0
  gradient_eq := fun _ ↦ rfl
  hessian_eq := fun _ _ ↦ rfl
  weak := by
    intro q j atomDirections hlength
    have hempty : atomDirections = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlength)
    subst atomDirections
    refine ⟨(state.second j q).toOn, ?_⟩
    intro K _hK _hKU
    exact ⟨(state.gradient_memLp j).restrict K,
      (state.hessian_memLp j q).restrict K⟩

/-- Forget excess finite gradient depth. -/
def mono
    {m r : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U) (hrm : r ≤ m) :
    FiniteGradientJetData r w state U where
  jet := data.jet
  gradient_eq := data.gradient_eq
  hessian_eq := data.hessian_eq
  weak := fun q j atomDirections hlength ↦
    data.weak q j atomDirections (hlength.trans hrm)

/-- Rebase a finite absolute gradient jet at one of its first derivatives.
The child's first two slots remain its genuine global gradient and Hessian;
all higher slots are read from the absolute jet by appending the parent
direction.  Local Hessian agreement is exactly what glues the two parts. -/
def rebaseAtOne
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {baseState childState : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData (m + 1) w baseState U)
    (k : Fin 2)
    (hhessian : ∀ j i, Set.EqOn (childState.hessian j i)
      (data.jet j [i, k]) U) :
    FiniteGradientJetData m w childState U where
  jet := fun j directions ↦ match directions with
    | [] => childState.gradient j
    | [i] => childState.hessian j i
    | _ :: _ :: _ => data.jet j (directions ++ [k])
  gradient_eq := fun _ ↦ rfl
  hessian_eq := fun _ _ ↦ rfl
  weak := by
    intro q j atomDirections hlength
    cases atomDirections with
    | nil =>
        refine ⟨(childState.second j q).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(childState.gradient_memLp j).restrict K,
          (childState.hessian_memLp j q).restrict K⟩
    | cons i tail =>
        cases tail with
        | nil =>
            have hm : 1 ≤ m := by simpa using hlength
            have hweak := data.weak q j [i, k] (by
              simp only [List.length_cons, List.length_nil]
              omega)
            exact hweak.congr_on
              (fun _ hx ↦ (hhessian j i hx).symm)
              (fun _ _ ↦ rfl)
        | cons r tail =>
            have hcurrent : (i :: r :: tail).length ≤ m := by
              simpa using hlength
            have hbound : ((i :: r :: tail) ++ [k]).length ≤ m + 1 := by
              simpa only [List.length_append, List.length_singleton] using
                Nat.add_le_add_right hcurrent 1
            simpa only [List.cons_append] using
              data.weak q j ((i :: r :: tail) ++ [k]) hbound

/-- Rebase through an auxiliary jet whose slots through order two are known
locally.  This is the form used after repeatedly advancing an absolute tower:
the low-slot agreement is preserved while the tower gains deeper layers. -/
def rebaseAtOneOfEqOnTwo
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {baseState childState : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData (m + 1) w baseState U)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (heq : ∀ j directions, directions.length ≤ 2 →
      Set.EqOn (data.jet j directions) (targetJet j directions) U)
    (k : Fin 2)
    (htarget : ∀ j i, targetJet j [i, k] = childState.hessian j i) :
    FiniteGradientJetData m w childState U :=
  data.rebaseAtOne k (fun j i ↦ by
    intro x hx
    calc
      childState.hessian j i x = targetJet j [i, k] x :=
        congrFun (htarget j i).symm x
      _ = data.jet j [i, k] x := (heq j [i, k] (by simp) hx).symm)

/-- Rebase an absolute finite jet at an arbitrary newest-first derivative
suffix.  The child's genuine gradient and Hessian occupy the first two local
slots; higher local words are read by appending the fixed absolute suffix. -/
def rebaseAtSuffix
    {m s : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {baseState childState : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData (m + s) w baseState U)
    (suffix : List (Fin 2)) (hsuffix : suffix.length = s)
    (hhessian : ∀ j i, Set.EqOn (childState.hessian j i)
      (data.jet j ([i] ++ suffix)) U) :
    FiniteGradientJetData m w childState U where
  jet := fun j directions ↦ match directions with
    | [] => childState.gradient j
    | [i] => childState.hessian j i
    | _ :: _ :: _ => data.jet j (directions ++ suffix)
  gradient_eq := fun _ ↦ rfl
  hessian_eq := fun _ _ ↦ rfl
  weak := by
    intro q j atomDirections hlength
    cases atomDirections with
    | nil =>
        refine ⟨(childState.second j q).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(childState.gradient_memLp j).restrict K,
          (childState.hessian_memLp j q).restrict K⟩
    | cons i tail =>
        cases tail with
        | nil =>
            have hm : 1 ≤ m := by simpa using hlength
            have hbound : ([i] ++ suffix).length ≤ m + s := by
              simp only [List.length_append, List.length_singleton, hsuffix]
              omega
            have hweak := data.weak q j ([i] ++ suffix) hbound
            exact hweak.congr_on
              (fun _ hx ↦ (hhessian j i hx).symm)
              (fun _ _ ↦ rfl)
        | cons r tail =>
            have hcurrent : (i :: r :: tail).length ≤ m := by
              simpa using hlength
            have hbound : ((i :: r :: tail) ++ suffix).length ≤ m + s := by
              simp only [List.length_append, hsuffix]
              omega
            simpa only [List.cons_append] using
              data.weak q j ((i :: r :: tail) ++ suffix) hbound

/-- Every positive-depth finite gradient jet contains the two local third
columns of its base H² state. -/
def localThirdColumns
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U) (hm : 1 ≤ m) :
    ∀ k, GlobalWeakH2State.LocalThirdColumn volume w state k U :=
  fun k ↦
    { third := fun j q ↦ data.jet j [q, k]
      weak := by
        intro j q
        rw [← data.hessian_eq j k]
        exact data.weak q j [k] (by simpa using hm) }

/-- Raise finite gradient readiness by one using a complete family of H²
states at the old top derivative order.  Only local equality of their
gradients with the retained representatives is required. -/
def succ
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U)
    (topState : DirectionWord (m + 1) → GlobalWeakH2State volume w)
    (hgradientTop : ∀ j directions
      (hlength : directions.length = m + 1),
      Set.EqOn ((topState ⟨directions, hlength⟩).gradient j)
        (data.jet j directions) U) :
    FiniteGradientJetData (m + 1) w state U where
  jet := extend data topState
  gradient_eq := by
    intro j
    rw [extend_of_length_le data topState j [] (by simp)]
    exact data.gradient_eq j
  hessian_eq := by
    intro j i
    rw [extend_of_length_le data topState j [i] (by simp)]
    exact data.hessian_eq j i
  weak := by
    intro q j atomDirections hlength
    by_cases htop : atomDirections.length = m + 1
    · let top := topState ⟨atomDirections, htop⟩
      have hlocal : HasWeakLineDerivAtOnLocallyL2 volume
          (top.gradient j) (top.hessian j q) (w q) U := by
        refine ⟨(top.second j q).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(top.gradient_memLp j).restrict K,
          (top.hessian_memLp j q).restrict K⟩
      rw [extend_of_length_le data topState j atomDirections hlength]
      rw [extend_next_top data topState j q atomDirections htop]
      exact hlocal.congr_on
        (fun _x hx ↦ hgradientTop j atomDirections htop hx)
        (fun _x _hx ↦ rfl)
    · have hlower : atomDirections.length ≤ m := by omega
      have hnext : (q :: atomDirections).length ≤ m + 1 := by
        simp only [List.length_cons]
        omega
      rw [extend_of_length_le data topState j atomDirections hlength]
      rw [extend_of_length_le data topState j (q :: atomDirections) hnext]
      exact data.weak q j atomDirections hlower

/-- Raise finite gradient readiness using top states whose gradients agree
with the retained representatives almost everywhere on the local domain.
This is the natural Sobolev form of `succ`; literal representative equality
is unnecessary for the weak-graph transport. -/
def succAE
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {state : GlobalWeakH2State volume w}
    (data : FiniteGradientJetData m w state U)
    (topState : DirectionWord (m + 1) → GlobalWeakH2State volume w)
    (hgradientTop : ∀ j directions
      (hlength : directions.length = m + 1),
      ∀ᵐ x ∂volume, x ∈ U →
        (topState ⟨directions, hlength⟩).gradient j x =
          data.jet j directions x) :
    FiniteGradientJetData (m + 1) w state U where
  jet := extend data topState
  gradient_eq := by
    intro j
    rw [extend_of_length_le data topState j [] (by simp)]
    exact data.gradient_eq j
  hessian_eq := by
    intro j i
    rw [extend_of_length_le data topState j [i] (by simp)]
    exact data.hessian_eq j i
  weak := by
    intro q j atomDirections hlength
    by_cases htop : atomDirections.length = m + 1
    · let top := topState ⟨atomDirections, htop⟩
      have hlocal : HasWeakLineDerivAtOnLocallyL2 volume
          (top.gradient j) (top.hessian j q) (w q) U := by
        refine ⟨(top.second j q).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(top.gradient_memLp j).restrict K,
          (top.hessian_memLp j q).restrict K⟩
      rw [extend_of_length_le data topState j atomDirections hlength]
      rw [extend_next_top data topState j q atomDirections htop]
      exact hlocal.congr_ae_on (hgradientTop j atomDirections htop)
        (.of_forall fun _ _ ↦ rfl)
    · have hlower : atomDirections.length ≤ m := by omega
      have hnext : (q :: atomDirections).length ≤ m + 1 := by
        simp only [List.length_cons]
        omega
      rw [extend_of_length_le data topState j atomDirections hlength]
      rw [extend_of_length_le data topState j (q :: atomDirections) hnext]
      exact data.weak q j atomDirections hlower

/-- The two local third columns complete the finite gradient jet of depth
one. -/
def ofLocalThirdColumns
    {U : Set Plane} {w : Fin 2 → Plane}
    (state : GlobalWeakH2State volume w)
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U) :
    FiniteGradientJetData 1 w state U where
  jet := localThirdGradientJet state columns
  gradient_eq := fun _ ↦ rfl
  hessian_eq := fun _ _ ↦ rfl
  weak := by
    intro q j atomDirections hlength
    cases atomDirections with
    | nil =>
        refine ⟨(state.second j q).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(state.gradient_memLp j).restrict K,
          (state.hessian_memLp j q).restrict K⟩
    | cons i tail =>
        have htail : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons] at hlength
          omega
        subst tail
        exact (columns i).weak j q

end FiniteGradientJetData

/-- A finite gradient jet coupled to the actual Sobolev level that supplies
its newest Hessian layer.  This invariant is exactly what makes the next
`Step.succ` usable without manual cross-word identifications. -/
structure FiniteGradientLevelData
    (m : ℕ) (w : Fin 2 → Plane)
    (baseState : GlobalWeakH2State volume w) (U : Set Plane) where
  level : Level volume w m
  jetData : FiniteGradientJetData m w baseState U
  top_hessian_eq : ∀ j q tail (hlength : tail.length = m),
    jetData.jet j (q :: tail) =
      (level.state ⟨tail, hlength⟩).hessian j q

namespace FiniteGradientLevelData

/-- Replace a coupled level by a propositionally equal one without changing
any jet representative.  This small transport is needed when associativity
of finite word lengths changes the visible type of a reindexed subtree. -/
def relevel
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (data : FiniteGradientLevelData m w baseState U)
    (target : Level volume w m) (hlevel : data.level = target) :
    FiniteGradientLevelData m w baseState U where
  level := target
  jetData := data.jetData
  top_hessian_eq := by
    intro j q tail hlength
    rw [← hlevel]
    exact data.top_hessian_eq j q tail hlength

/-- Restrict the local weak graphs of a coupled gradient level while keeping
its global states and exact top Hessian identities unchanged. -/
def restrict
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (data : FiniteGradientLevelData m w baseState U) (hVU : V ⊆ U) :
    FiniteGradientLevelData m w baseState V where
  level := data.level
  jetData := data.jetData.restrict hVU
  top_hessian_eq := data.top_hessian_eq

/-- Change only the propositionally equal local domain indexing a finite
gradient level, preserving every representative literally. -/
def redomain
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (data : FiniteGradientLevelData m w baseState U) (hUV : U = V) :
    FiniteGradientLevelData m w baseState V := by
  subst V
  exact data

@[simp] theorem redomain_jet
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (data : FiniteGradientLevelData m w baseState U) (hUV : U = V) :
    (data.redomain hUV).jetData.jet = data.jetData.jet := by
  subst V
  rfl

@[simp] theorem redomain_level
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (data : FiniteGradientLevelData m w baseState U) (hUV : U = V) :
    (data.redomain hUV).level = data.level := by
  subst V
  rfl

/-- Initial coupled level: the unique order-zero word carries the base H²
state itself. -/
def base
    {U : Set Plane} {w : Fin 2 → Plane}
    (state : GlobalWeakH2State volume w) :
    FiniteGradientLevelData 0 w state U where
  level := { state := fun _word ↦ state }
  jetData := FiniteGradientJetData.base state
  top_hessian_eq := by
    intro j q tail hlength
    have htail : tail = [] :=
      List.eq_nil_of_length_eq_zero hlength
    subst tail
    rfl

/-- Initialize the first absolute derivative level from two genuine global
weak `H²` child states.  Almost-everywhere local agreement of their gradients
with the parent Hessian columns is sufficient and is preserved in the
finite-gradient weak graphs. -/
def firstOfChildrenAE
    {U : Set Plane} {w : Fin 2 → Plane}
    (state : GlobalWeakH2State volume w)
    (child : Fin 2 → GlobalWeakH2State volume w)
    (hgradient : ∀ k j, ∀ᵐ x ∂volume, x ∈ U →
      (child k).gradient j x = state.hessian j k x) :
    FiniteGradientLevelData 1 w state U := by
  let baseJet := FiniteGradientJetData.base (U := U) state
  let topState : DirectionWord 1 → GlobalWeakH2State volume w :=
    fun word ↦ child (DirectionWord.head word)
  have htop : ∀ j directions (hlength : directions.length = 1),
      ∀ᵐ x ∂volume, x ∈ U →
        (topState ⟨directions, hlength⟩).gradient j x =
          baseJet.jet j directions x := by
    intro j directions hlength
    rcases directions with _ | ⟨k, tail⟩
    · simp at hlength
    · have htail : tail = [] := by
        apply List.eq_nil_of_length_eq_zero
        simpa using hlength
      subst tail
      change ∀ᵐ x ∂volume, x ∈ U →
        (child k).gradient j x = state.hessian j k x
      exact hgradient k j
  let nextJet := baseJet.succAE topState htop
  exact
    { level := { state := topState }
      jetData := nextJet
      top_hessian_eq := by
        intro j q tail hlength
        exact FiniteGradientJetData.extend_next_top
          baseJet topState j q tail hlength }

/-- One genuine geometric tower step.  Plateau equality identifies each new
child gradient with the retained top Hessian; the child's own Hessian then
becomes the next exact top slot. -/
def succ
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (data : FiniteGradientLevelData m w baseState U)
    (step : Level.Step volume w data.level V)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    FiniteGradientLevelData (m + 1) w baseState U := by
  have hgradientTop : ∀ j directions
      (hlength : directions.length = m + 1),
      Set.EqOn
        (((step.succ volume w).state ⟨directions, hlength⟩).gradient j)
        (data.jetData.jet j directions) U := by
    intro j directions hlength
    cases directions with
    | nil => simp at hlength
    | cons q tail =>
        have htail : tail.length = m := by
          simp only [List.length_cons] at hlength
          omega
        intro x hx
        change ((step.succ volume w).state
            (DirectionWord.cons q ⟨tail, htail⟩)).gradient j x =
          data.jetData.jet j (q :: tail) x
        calc
          ((step.succ volume w).state
              (DirectionWord.cons q ⟨tail, htail⟩)).gradient j x =
              (data.level.state ⟨tail, htail⟩).hessian j q x :=
            step.succ_gradient_on_plateau volume w
              ⟨tail, htail⟩ q j (hplateau x hx)
          _ = data.jetData.jet j (q :: tail) x :=
            congrFun (data.top_hessian_eq j q tail htail).symm x
  let nextJet := data.jetData.succ
    (step.succ volume w).state hgradientTop
  exact
    { level := step.succ volume w
      jetData := nextJet
      top_hessian_eq := by
        intro j q tail hlength
        exact FiniteGradientJetData.extend_next_top
          data.jetData (step.succ volume w).state j q tail hlength }

/-- A tower successor preserves every previously constructed gradient slot.
Only the new top derivative layer is replaced by Hessians of the successor
states. -/
theorem succ_jet_eq_of_length_le
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (data : FiniteGradientLevelData m w baseState U)
    (step : Level.Step volume w data.level V)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (j : Fin 2) (directions : List (Fin 2))
    (hlength : directions.length ≤ m + 1) :
    (data.succ step hplateau).jetData.jet j directions =
      data.jetData.jet j directions := by
  exact FiniteGradientJetData.extend_of_length_le
    data.jetData (step.succ volume w).state j directions hlength

/-- Advance a first gradient level while preserving an established local
reading of all source-relevant slots through length two. -/
def succPreservingEqOnTwo
    {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (data : { levelData : FiniteGradientLevelData 1 w baseState U //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) U })
    (step : Level.Step volume w data.1.level V)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    { levelData : FiniteGradientLevelData 2 w baseState U //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) U } := by
  let next := data.1.succ step hplateau
  refine ⟨next, ?_⟩
  intro j directions hlength
  rw [show next.jetData.jet j directions =
      data.1.jetData.jet j directions by
    exact data.1.succ_jet_eq_of_length_le step hplateau
      j directions hlength]
  exact data.2 j directions hlength

/-- Advance any positive-depth gradient tower while preserving a previously
established local reading of the source-relevant slots through length two.
This is the iterable form of `succPreservingEqOnTwo`. -/
def succPreservingEqOnTwoOfPositive
    {m : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (data : { levelData : FiniteGradientLevelData m w baseState U //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) U })
    (hm : 1 ≤ m)
    (step : Level.Step volume w data.1.level V)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    { levelData : FiniteGradientLevelData (m + 1) w baseState U //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) U } := by
  let next := data.1.succ step hplateau
  refine ⟨next, ?_⟩
  intro j directions hlength
  rw [show next.jetData.jet j directions =
      data.1.jetData.jet j directions by
    exact data.1.succ_jet_eq_of_length_le step hplateau j directions (by
      omega)]
  exact data.2 j directions hlength

/-- Advance a relative gradient tower by restricting one ambient global step
to the descendants of its fixed parent.  The result is normalized back to
the canonical `descendantLevel`, so this constructor can be iterated without
accumulating transports or changing the selected analytic states. -/
def succAlongGlobalDescendant
    {n r : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    {globalLevel : Level volume w (n + r)}
    (data : FiniteGradientLevelData r w baseState U)
    (word : DirectionWord n)
    (hlevel : data.level = descendantLevel w globalLevel word)
    (step : Level.Step volume w globalLevel V)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    FiniteGradientLevelData (r + 1) w baseState U := by
  let aligned := data.relevel (descendantLevel w globalLevel word) hlevel
  let next := aligned.succ (descendantStep w step word) hplateau
  exact next.relevel
    (descendantLevel (n := n) (r := r + 1) w
      (step.succ volume w) word)
    (descendantStep_succ w step word)

/-- Iterable form of `succAlongGlobalDescendant`: besides normalizing the
relative level, it preserves the established local interpretation of every
source-relevant gradient slot through order two. -/
def succAlongGlobalDescendantPreservingEqOnTwo
    {n r : ℕ} {U V : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    {globalLevel : Level volume w (n + r)}
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (data : { levelData : FiniteGradientLevelData r w baseState U //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) U })
    (hr : 1 ≤ r) (word : DirectionWord n)
    (hlevel : data.1.level = descendantLevel w globalLevel word)
    (step : Level.Step volume w globalLevel V)
    (hplateau : ∀ x ∈ U,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    { next : { levelData : FiniteGradientLevelData (r + 1) w baseState U //
        ∀ j directions, directions.length ≤ 2 →
          Set.EqOn (levelData.jetData.jet j directions)
            (targetJet j directions) U } //
      next.1.level = descendantLevel (n := n) (r := r + 1) w
        (step.succ volume w) word } := by
  let alignedData := data.1.relevel
    (descendantLevel w globalLevel word) hlevel
  let aligned : { levelData : FiniteGradientLevelData r w baseState U //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) U } :=
    ⟨alignedData, data.2⟩
  let raw := succPreservingEqOnTwoOfPositive targetJet aligned hr
    (descendantStep w step word) hplateau
  let normalized := raw.1.relevel
    (descendantLevel (n := n) (r := r + 1) w
      (step.succ volume w) word)
    (descendantStep_succ w step word)
  exact ⟨⟨normalized, raw.2⟩, rfl⟩

end FiniteGradientLevelData

/-- A finite chain of genuine ambient analytic steps, all with a plateau on
the same retained equation domain.  The indices remember both the absolute
starting level `n + r` and the split needed to read descendants above a fixed
word of length `n`; no state or step is reconstructed from an abstract jet. -/
inductive GlobalPlateauStepChain
    (w : Fin 2 → Plane) (Ueq : Set Plane) {n r : ℕ}
    (base : Level volume w (n + r)) :
    (s : ℕ) → Level volume w (n + (r + s)) → Type
  | nil : GlobalPlateauStepChain w Ueq base 0 base
  | succ {s : ℕ} {top : Level volume w (n + (r + s))}
      (previous : GlobalPlateauStepChain w Ueq base s top)
      {V : Set Plane} (step : Level.Step volume w top V)
      (plateau : ∀ x ∈ Ueq,
        step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
      GlobalPlateauStepChain w Ueq base (s + 1) (step.succ volume w)

/-- Head-first form of a finite ambient analytic chain.  Unlike the snoc form
above, its recursive tail begins at the genuine successor of the first stored
step.  This is the orientation needed to propagate terminal equations. -/
inductive ForwardPlateauStepChain
    (w : Fin 2 → Plane) (Ueq : Set Plane) :
    {p : ℕ} → Level volume w p → ℕ → Type
  | nil {p : ℕ} {base : Level volume w p} :
      ForwardPlateauStepChain w Ueq base 0
  | cons {p s : ℕ} {base : Level volume w p} {V : Set Plane}
      (step : Level.Step volume w base V)
      (plateau : ∀ x ∈ Ueq,
        step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
      (tail : ForwardPlateauStepChain w Ueq
        (step.succ volume w) s) :
      ForwardPlateauStepChain w Ueq base (s + 1)

namespace ForwardPlateauStepChain

/-- The actual terminal level of a head-first chain, with its order retained
dependently rather than normalized by arithmetic casts. -/
def terminalLevel
    {p s : ℕ} {Ueq : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w p}
    (chain : ForwardPlateauStepChain w Ueq base s) :
    Σ q : ℕ, Level volume w q := by
  cases chain with
  | nil => exact ⟨p, base⟩
  | cons _step _plateau tail => exact tail.terminalLevel

/-- Append one genuine analytic step at the exact dependent terminal level
of a head-first chain. -/
def snoc
    {p s : ℕ} {Ueq V : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w p}
    (chain : ForwardPlateauStepChain w Ueq base s)
    (step : Level.Step volume w chain.terminalLevel.2 V)
    (plateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    ForwardPlateauStepChain w Ueq base (s + 1) := by
  cases chain with
  | nil =>
      exact ForwardPlateauStepChain.cons step plateau
        ForwardPlateauStepChain.nil
  | cons first firstPlateau tail =>
      exact ForwardPlateauStepChain.cons first firstPlateau
        (tail.snoc step plateau)

/-- Exact data extending a head-first chain at its dependent terminal level.
The extended chain is determined by `snoc`, so the new analytic witness
cannot be detached from its prefix. -/
structure TerminalExtension
    {p s : ℕ} {Ueq : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w p}
    (chain : ForwardPlateauStepChain w Ueq base s)
    (V : Set Plane) (ψ : Plane → ℝ) where
  step : Level.Step volume w chain.terminalLevel.2 V
  cutoff_eq : step.cutoff = ψ
  plateau : ∀ x ∈ Ueq,
    step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)

/-- The actual extended chain carried by terminal extension data. -/
def TerminalExtension.extendedChain
    {p s : ℕ} {Ueq : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w p}
    {chain : ForwardPlateauStepChain w Ueq base s}
    {V : Set Plane} {ψ : Plane → ℝ}
    (extension : TerminalExtension chain V ψ) :
    ForwardPlateauStepChain w Ueq base (s + 1) :=
  chain.snoc extension.step extension.plateau

/-- Restrict the common plateau of a stored chain to a smaller retained
equation domain without changing any analytic step or state. -/
def restrict
    {p s : ℕ} {V Ueq : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w p}
    (chain : ForwardPlateauStepChain w Ueq base s)
    (hVU : V ⊆ Ueq) : ForwardPlateauStepChain w V base s := by
  cases chain with
  | nil => exact ForwardPlateauStepChain.nil
  | cons step plateau tail =>
      exact ForwardPlateauStepChain.cons step
        (fun x hx ↦ plateau x (hVU hx)) (tail.restrict hVU)

/-- Plateau restriction preserves the literal dependent terminal level. -/
theorem terminalLevel_restrict
    {p s : ℕ} {V Ueq : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w p}
    (chain : ForwardPlateauStepChain w Ueq base s)
    (hVU : V ⊆ Ueq) :
    (chain.restrict hVU).terminalLevel = chain.terminalLevel := by
  induction chain with
  | nil => rfl
  | cons step plateau tail ih =>
      exact ih

/-- Transport a step along equality of dependent level packages. -/
def castStep
    {w : Fin 2 → Plane} {V : Set Plane}
    {left right : Σ q : ℕ, Level volume w q}
    (h : left = right) (step : Level.Step volume w right.2 V) :
    Level.Step volume w left.2 V := by
  cases h
  exact step

@[simp] theorem castStep_cutoff
    {w : Fin 2 → Plane} {V : Set Plane}
    {left right : Σ q : ℕ, Level volume w q}
    (h : left = right) (step : Level.Step volume w right.2 V) :
    (castStep h step).cutoff = step.cutoff := by
  cases h
  rfl

/-- Fold a head-first ambient chain into one relative gradient bridge.  The
level-alignment witness is consumed at each step; the final source constructor
needs only the resulting jet and its low-slot agreement. -/
def advanceDescendantBridge
    {n r s : ℕ} {Ueq : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    {base : Level volume w (n + r)}
    (chain : ForwardPlateauStepChain w Ueq base s)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (data : { levelData : FiniteGradientLevelData r w baseState Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) Ueq })
    (hr : 1 ≤ r) (word : DirectionWord n)
    (hlevel : data.1.level = descendantLevel w base word) :
    { result : FiniteGradientLevelData (r + s) w baseState Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (result.jetData.jet j directions)
          (targetJet j directions) Ueq } := by
  cases chain with
  | nil =>
      exact data
  | @cons p s base V step plateau tail =>
      let next :=
        FiniteGradientLevelData.succAlongGlobalDescendantPreservingEqOnTwo
          targetJet data hr word hlevel step plateau
      let result := advanceDescendantBridge (n := n) (r := r + 1)
        (baseState := baseState)
        tail targetJet next.1 (by omega) word next.2
      have hdepth : (r + 1) + s = r + (s + 1) := by omega
      rw [hdepth] at result
      exact result

end ForwardPlateauStepChain

/-- Finite coefficient-localization schedule aligned with a head-first chain.
There is one cutoff for every source transition, including the terminal
depth-one to depth-zero transition after the last analytic step. -/
inductive ForwardCoefficientCutoffSchedule
    (w : Fin 2 → Plane) (Ueq : Set Plane) :
    (a : Fin 2 → Fin 2 → Plane → ℝ) → ℕ → Type
  | last (a : Fin 2 → Fin 2 → Plane → ℝ)
      (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
      (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq) :
      ForwardCoefficientCutoffSchedule w Ueq a 0
  | cons {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
      (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
      (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq)
      (tail : ForwardCoefficientCutoffSchedule w Ueq
        (VariableEllipticCutoffSource.coefficient χ a) s) :
      ForwardCoefficientCutoffSchedule w Ueq a (s + 1)

namespace ForwardCoefficientCutoffSchedule

/-- First coefficient cutoff, shared by the root-to-first-successor
transition independently of the remaining schedule length. -/
def firstCutoff
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    Plane → ℝ := by
  cases schedule with
  | last _ χ _ _ _ => exact χ
  | cons χ _ _ _ _ => exact χ

theorem firstCutoff_smooth
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    ContDiff ℝ ∞ schedule.firstCutoff := by
  cases schedule with
  | last _ _ smooth _ _ => exact smooth
  | cons _ smooth _ _ _ => exact smooth

theorem firstCutoff_compact
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    HasCompactSupport schedule.firstCutoff := by
  cases schedule with
  | last _ _ _ compact _ => exact compact
  | cons _ _ compact _ _ => exact compact

theorem firstCutoff_support
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    tsupport schedule.firstCutoff ⊆ Ueq := by
  cases schedule with
  | last _ _ _ _ support => exact support
  | cons _ _ _ support _ => exact support

/-- Coefficient matrix seen on the first successor level. -/
def firstCoefficient
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    Fin 2 → Fin 2 → Plane → ℝ :=
  VariableEllipticCutoffSource.coefficient schedule.firstCutoff a

/-- Coefficient matrix after all scheduled relocalizations. -/
def finalCoefficient
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    Fin 2 → Fin 2 → Plane → ℝ := by
  cases schedule with
  | last _ χ _ _ _ =>
      exact VariableEllipticCutoffSource.coefficient χ a
  | cons χ _ _ _ tail =>
      exact tail.finalCoefficient

/-- Append the cutoff used for the new terminal depth-one-to-zero source
transition while retaining all earlier localizations. -/
def snoc
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq) :
    ForwardCoefficientCutoffSchedule w Ueq a (s + 1) := by
  cases schedule with
  | last a χ₀ hχ₀ hχ₀c hχ₀U =>
      exact ForwardCoefficientCutoffSchedule.cons χ₀ hχ₀ hχ₀c hχ₀U
        (ForwardCoefficientCutoffSchedule.last
          (VariableEllipticCutoffSource.coefficient χ₀ a)
          χ smooth compact support)
  | cons χ₀ hχ₀ hχ₀c hχ₀U tail =>
      exact ForwardCoefficientCutoffSchedule.cons χ₀ hχ₀ hχ₀c hχ₀U
        (tail.snoc χ smooth compact support)

/-- Appending a scheduled cutoff localizes the previously final coefficient
matrix exactly once. -/
theorem finalCoefficient_snoc
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq) :
    (schedule.snoc χ smooth compact support).finalCoefficient =
      VariableEllipticCutoffSource.coefficient χ schedule.finalCoefficient := by
  induction schedule with
  | last => rfl
  | cons χ₀ hχ₀ hχ₀c hχ₀U tail ih =>
      exact ih

/-- Terminal schedule extension leaves the coefficient matrix at the first
successor level unchanged. -/
theorem firstCoefficient_snoc
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq) :
    (schedule.snoc χ smooth compact support).firstCoefficient =
      schedule.firstCoefficient := by
  cases schedule <;> rfl

/-- A length-`s` schedule using the same localization cutoff at every source
transition.  It contains `s+1` occurrences, including the terminal one. -/
def repeated
    (w : Fin 2 → Plane) (Ueq : Set Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq) :
    (s : ℕ) → ForwardCoefficientCutoffSchedule w Ueq a s
  | 0 => ForwardCoefficientCutoffSchedule.last a χ smooth compact support
  | s + 1 => ForwardCoefficientCutoffSchedule.cons χ smooth compact support
      (repeated w Ueq (VariableEllipticCutoffSource.coefficient χ a)
        χ smooth compact support s)

/-- The repeated schedule's final coefficient still equals the original
matrix wherever the repeated cutoff is one. -/
theorem repeat_finalCoefficient_apply_of_eq_one
    (w : Fin 2 → Plane) (Ueq O : Set Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq)
    (χ_one : ∀ x ∈ O, χ x = 1) (s : ℕ)
    (i j : Fin 2) {x : Plane} (hx : x ∈ O) :
    (repeated w Ueq a χ smooth compact support s).finalCoefficient i j x =
      a i j x := by
  induction s generalizing a with
  | zero =>
      change χ x * a i j x = a i j x
      rw [χ_one x hx, one_mul]
  | succ s ih =>
      change (repeated w Ueq
        (VariableEllipticCutoffSource.coefficient χ a)
        χ smooth compact support s).finalCoefficient i j x = a i j x
      rw [ih (VariableEllipticCutoffSource.coefficient χ a)]
      change χ x * a i j x = a i j x
      rw [χ_one x hx, one_mul]

/-- Every final coefficient produced by an explicit schedule is compactly
supported. -/
theorem finalCoefficient_hasCompactSupport
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    ∀ i j, HasCompactSupport (schedule.finalCoefficient i j) := by
  induction schedule with
  | last a χ smooth compact support =>
      exact VariableEllipticCutoffSource.coefficient_hasCompactSupport a compact
  | cons χ smooth compact support tail ih =>
      exact ih

/-- Smooth input coefficients remain smooth after every scheduled
localization. -/
theorem finalCoefficient_contDiff
    {w : Fin 2 → Plane} {Ueq : Set Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ} {s : ℕ}
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) :
    ∀ i j, ContDiff ℝ ∞ (schedule.finalCoefficient i j) := by
  cases schedule with
  | last a χ smooth compact support =>
      exact VariableEllipticCutoffSource.coefficient_contDiff a smooth has
  | @cons a s χ smooth compact support tail =>
      exact finalCoefficient_contDiff tail
        (VariableEllipticCutoffSource.coefficient_contDiff a smooth has)

end ForwardCoefficientCutoffSchedule

namespace GlobalPlateauStepChain

/-- Dependent view of a nonempty chain as its exact prefix and last stored
analytic step.  The terminal equality prevents replacing the last level by a
merely isomorphic or independently chosen one. -/
structure SnocView
    {n r s : ℕ} {Ueq : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w (n + r)}
    (top : Level volume w (n + (r + (s + 1)))) where
  middle : Level volume w (n + (r + s))
  V : Set Plane
  previous : GlobalPlateauStepChain w Ueq base s middle
  step : Level.Step volume w middle V
  plateau : ∀ x ∈ Ueq,
    step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)
  terminal_eq : step.succ volume w = top

/-- Every positive-length chain has a canonical `SnocView`. -/
def unsnoc
    {n r s : ℕ} {Ueq : Set Plane} {w : Fin 2 → Plane}
    {base : Level volume w (n + r)}
    {top : Level volume w (n + (r + (s + 1)))}
    (chain : GlobalPlateauStepChain w Ueq base (s + 1) top) :
    SnocView (Ueq := Ueq) (base := base) top := by
  cases chain with
  | succ previous step plateau =>
      exact
        { middle := _
          V := _
          previous := previous
          step := step
          plateau := plateau
          terminal_eq := rfl }

/-- Fold a concrete ambient step chain into the relative gradient bridge over
one fixed parent.  Every recursive call uses the exact stored global step;
the output remains aligned with the descendant subtree of the chain's actual
top level and preserves all source-relevant slots through order two. -/
def advanceDescendantBridge
    {n r s : ℕ} {Ueq : Set Plane} {w : Fin 2 → Plane}
    {baseState : GlobalWeakH2State volume w}
    {base : Level volume w (n + r)}
    {top : Level volume w (n + (r + s))}
    (chain : GlobalPlateauStepChain w Ueq base s top)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (data : { levelData : FiniteGradientLevelData r w baseState Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (targetJet j directions) Ueq })
    (hr : 1 ≤ r) (word : DirectionWord n)
    (hlevel : data.1.level = descendantLevel w base word) :
    { result : { levelData : FiniteGradientLevelData (r + s) w
          baseState Ueq //
        ∀ j directions, directions.length ≤ 2 →
          Set.EqOn (levelData.jetData.jet j directions)
            (targetJet j directions) Ueq } //
      result.1.level = descendantLevel (n := n) (r := r + s) w top word } := by
  induction chain with
  | nil =>
      exact ⟨data, hlevel⟩
  | @succ s top previous V step plateau ih =>
      let prior := ih
      exact FiniteGradientLevelData.succAlongGlobalDescendantPreservingEqOnTwo
        targetJet prior.1 (by omega) word prior.2 step plateau

end GlobalPlateauStepChain

/-- The cutoff expression itself globalizes the derivative of every
first-order localized load.  It needs the second raw load layer and the local
third columns, but no fourth derivative of the unknown. -/
theorem localizedFirstLoad_globalize
    {U : Set Plane} {w : Fin 2 → Plane}
    (χ : Plane → ℝ) (a : Fin 2 → Fin 2 → Plane → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (state : GlobalWeakH2State volume w)
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U)
    (r : Plane → ℝ) (R : Fin 2 → Plane → ℝ)
    (S : Fin 2 → Fin 2 → Plane → ℝ)
    (hr : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      r (R q) (w q) U)
    (hR : ∀ k q, HasWeakLineDerivAtOnLocallyL2 volume
      (R k) (S k q) (w q) U)
    (k q : Fin 2) :
    MemLp
        (VariableEllipticCutoffSourceExpression.localizedLoadJet
          χ w a (secondLoadJet r R S)
          (localThirdGradientJet state columns) [k]) 2 volume ∧
      MemLp
        (VariableEllipticCutoffSourceExpression.localizedLoadJet
          χ w a (secondLoadJet r R S)
          (localThirdGradientJet state columns) [q, k]) 2 volume ∧
      HasWeakLineDerivAt volume
        (VariableEllipticCutoffSourceExpression.localizedLoadJet
          χ w a (secondLoadJet r R S)
          (localThirdGradientJet state columns) [k])
        (VariableEllipticCutoffSourceExpression.localizedLoadJet
          χ w a (secondLoadJet r R S)
          (localThirdGradientJet state columns) [q, k]) (w q) := by
  apply VariableEllipticCutoffSourceExpression.localizedLoadJet_globalize_step
    χ w a hχ hχc hχU has
      (secondLoadJet r R S) (localThirdGradientJet state columns) [k] q
  · intro atomDirections hatom
    cases atomDirections with
    | nil => exact hr q
    | cons i tail =>
        have htail : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons, List.length_nil] at hatom
          omega
        subst tail
        exact hR i q
  · intro j atomDirections hatom
    cases atomDirections with
    | nil =>
        refine ⟨(state.second j q).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(state.gradient_memLp j).restrict K,
          (state.hessian_memLp j q).restrict K⟩
    | cons i tail =>
        have htail : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons, List.length_nil] at hatom
          omega
        subst tail
        exact (columns i).weak j q

/-- The recursive equation data attached to one already-globalized parent
state.  Its direction word is internal to that equation: after a cutoff one
may reset it to `[]` and put the cutoff commutator into `loadJet []`. -/
structure ParentCycleData (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w) where
  loadJet : List (Fin 2) → Plane → ℝ
  gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ
  directions : List (Fin 2)
  gradient_eq : ∀ j, gradientJet j directions = state.gradient j
  hessian_eq : ∀ j i,
    gradientJet j (i :: directions) = state.hessian j i
  load_weak : ∀ k atomDirections,
    atomDirections.length ≤ directions.length →
    HasWeakLineDerivAtOnLocallyL2 volume
      (loadJet atomDirections) (loadJet (k :: atomDirections)) (w k) Set.univ
  gradient_weak : ∀ k j atomDirections,
    atomDirections.length ≤ directions.length →
    HasWeakLineDerivAtOnLocallyL2 volume
      (gradientJet j atomDirections)
      (gradientJet j (k :: atomDirections)) (w k) Set.univ
  source_memLp : MemLp
    (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (equationSource w a directions)) 2 volume
  sourceNext_memLp : ∀ k, MemLp
    (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k) (equationSource w a directions))) 2 volume
  equation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux a (fun j ↦ gradientJet j directions) i x) =
    ∫ x, φ x * SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (equationSource w a directions) x

/-- A reset parent whose load jet is already prepared through the one extra
finite layer needed for the next successor assembly.  The derivative is an
actual slot of the same jet, rather than an unrelated witness function. -/
structure SecondReadyCycleData (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w) where
  cycle : ParentCycleData w a state
  directions_eq_nil : cycle.directions = []
  load_second : ∀ k q, HasWeakLineDerivAtOnLocallyL2 volume
    (cycle.loadJet [k]) (cycle.loadJet [q, k]) (w q) Set.univ

/-- A reset cycle with an honest finite load jet through relative order
`m + 1`.  Readiness is finite and explicit: no all-order source regularity is
hidden in the structure. -/
structure LoadReadyCycleData (m : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w) where
  cycle : ParentCycleData w a state
  directions_eq_nil : cycle.directions = []
  load_ready : ∀ q atomDirections,
    atomDirections.length ≤ m →
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.loadJet atomDirections)
      (cycle.loadJet (q :: atomDirections)) (w q) Set.univ

namespace ParentCycleData

/-- Rebase a retained equation on an almost-everywhere equal scalar
representative. Its gradient, Hessian and equation are unchanged. -/
def replaceValue
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state) (f : Plane → ℝ)
    (hf : state.value =ᵐ[volume] f) :
    ParentCycleData w a
      (GlobalWeakH2State.replaceValue volume w state f hf) where
  loadJet := cycle.loadJet
  gradientJet := cycle.gradientJet
  directions := cycle.directions
  gradient_eq := cycle.gradient_eq
  hessian_eq := cycle.hessian_eq
  load_weak := cycle.load_weak
  gradient_weak := cycle.gradient_weak
  source_memLp := cycle.source_memLp
  sourceNext_memLp := cycle.sourceNext_memLp
  equation := cycle.equation

end ParentCycleData

namespace SecondReadyCycleData

/-- The fixed second-ready interface is exactly finite load readiness of
depth one. -/
def toLoadReadyOne
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : SecondReadyCycleData w a state) :
    LoadReadyCycleData 1 w a state where
  cycle := data.cycle
  directions_eq_nil := data.directions_eq_nil
  load_ready := by
    intro q atomDirections hlength
    cases atomDirections with
    | nil =>
        exact data.cycle.load_weak q [] (by
          simp [data.directions_eq_nil])
    | cons k tail =>
        have htail : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons] at hlength
          omega
        subst tail
        exact data.load_second k q

end SecondReadyCycleData

namespace LoadReadyCycleData

/-- Change only the a.e. scalar representative of the root state. -/
def replaceValue
    {m : ℕ} {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LoadReadyCycleData m w a state) (f : Plane → ℝ)
    (hf : state.value =ᵐ[volume] f) :
    LoadReadyCycleData m w a
      (GlobalWeakH2State.replaceValue volume w state f hf) where
  cycle := data.cycle.replaceValue f hf
  directions_eq_nil := data.directions_eq_nil
  load_ready := data.load_ready

/-- Forget excess finite load depth. -/
def mono
    {m r : ℕ} {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LoadReadyCycleData m w a state) (hrm : r ≤ m) :
    LoadReadyCycleData r w a state where
  cycle := data.cycle
  directions_eq_nil := data.directions_eq_nil
  load_ready := fun q atomDirections hlength ↦
    data.load_ready q atomDirections (hlength.trans hrm)

/-- Read the cycle's finite load readiness on any smaller local domain. -/
def toFiniteLoadJetData
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LoadReadyCycleData m w a state) :
    FiniteLoadJetData m w U where
  jet := data.cycle.loadJet
  weak := fun q atomDirections hlength ↦
    (data.load_ready q atomDirections hlength).restrict
      (Set.subset_univ U)

/-- Any finite-ready cycle of positive depth supplies the fixed second-ready
interface consumed by one induction stage. -/
def toSecondReady
    {m : ℕ} {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LoadReadyCycleData m w a state) (hm : 1 ≤ m) :
    SecondReadyCycleData w a state where
  cycle := data.cycle
  directions_eq_nil := data.directions_eq_nil
  load_second := by
    intro k q
    exact data.load_ready q [k] (by simpa using hm)

end LoadReadyCycleData

namespace ParentCycleData

/-- A reset parent is canonically load-ready at depth zero.  Even this base
case records the genuine weak graph of its zeroth load slot; it is not an
empty placeholder for the recursive invariant. -/
def toLoadReadyZeroOfDirectionsEqNil
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (hdirections : cycle.directions = []) :
    LoadReadyCycleData 0 w a state where
  cycle := cycle
  directions_eq_nil := hdirections
  load_ready := by
    intro q atomDirections hlength
    have hempty : atomDirections = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlength)
    subst atomDirections
    exact cycle.load_weak q [] (by simp)

/-- The current recursive source represented by a parent cycle. -/
def currentSource {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state) : Plane → ℝ :=
  SmoothLinearExpr.eval (atomValue cycle.loadJet cycle.gradientJet)
    (equationSource w a cycle.directions)

/-- The weak directional derivative of the current recursive source. -/
def currentSourceDerivative {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state) (k : Fin 2) : Plane → ℝ :=
  SmoothLinearExpr.eval (atomValue cycle.loadJet cycle.gradientJet)
    (SmoothLinearExpr.directionalDerivative
      (SourceAtom.next k) (w k) (equationSource w a cycle.directions))

/-- Source of the equation for the `k`-directional derivative of the
parent unknown. -/
def nextSource {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state) (k : Fin 2) : Plane → ℝ :=
  SmoothLinearExpr.eval (atomValue cycle.loadJet cycle.gradientJet)
    (equationSource w a (k :: cycle.directions))

/-- Formal weak derivative of the recursively generated next source. -/
def nextSourceDerivative {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state) (k q : Fin 2) : Plane → ℝ :=
  SmoothLinearExpr.eval (atomValue cycle.loadJet cycle.gradientJet)
    (SmoothLinearExpr.directionalDerivative
      (SourceAtom.next q) (w q)
      (equationSource w a (k :: cycle.directions)))

/-- Formal successor-source derivative evaluated with a freshly extended
finite jet. -/
def nextSourceDerivativeUsing {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (k q : Fin 2) : Plane → ℝ :=
  SmoothLinearExpr.eval (atomValue loadJet gradientJet)
    (SmoothLinearExpr.directionalDerivative
      (SourceAtom.next q) (w q)
      (equationSource w a (k :: cycle.directions)))

/-- The current source has the weak derivative stored syntactically by the
cycle.  Only the finite atoms occurring at the current order are used. -/
theorem currentSource_hasWeakLineDerivAt
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k : Fin 2) :
    HasWeakLineDerivAt volume cycle.currentSource
      (cycle.currentSourceDerivative k) (w k) := by
  have hlocal := hasWeakLineDerivAtOnLocallyL2_equationSource_of_order
    w a has cycle.loadJet cycle.gradientJet cycle.directions k
      (cycle.load_weak k) (cycle.gradient_weak k)
  intro φ hφ hφc
  exact hlocal.1 φ hφ hφc (fun x _hx ↦ Set.mem_univ x)

/-- The recursively generated next source is globally `L²`. -/
theorem nextSource_memLp
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k : Fin 2) :
    MemLp (cycle.nextSource k) 2 volume := by
  have hG : ∀ j, MemLp (cycle.gradientJet j cycle.directions) 2 volume := by
    intro j
    rw [cycle.gradient_eq j]
    exact state.gradient_memLp j
  have hH : ∀ j i,
      MemLp (cycle.gradientJet j (i :: cycle.directions)) 2 volume := by
    intro j i
    rw [cycle.hessian_eq j i]
    exact state.hessian_memLp j i
  have hnext := differentiatedSource_memLp w (w k) a
    (fun j ↦ cycle.gradientJet j cycle.directions)
    (fun j i ↦ cycle.gradientJet j (i :: cycle.directions))
    (cycle.currentSourceDerivative k) hac has hG hH
    (cycle.sourceNext_memLp k)
  rw [show cycle.nextSource k = differentiatedSource w (w k) a
      (fun j ↦ cycle.gradientJet j cycle.directions)
      (fun j i ↦ cycle.gradientJet j (i :: cycle.directions))
      (cycle.currentSourceDerivative k) from
    eval_equationSource_cons w a cycle.loadJet cycle.gradientJet
      cycle.directions k]
  exact hnext

/-- One finite extension of the load and gradient jets gives the local weak
derivative needed to relocalize a successor source.  The premises stop at the
exact order `directions.length + 1`; no all-order jet is assumed. -/
theorem nextSource_hasWeakLineDerivAtOnLocallyL2
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k q : Fin 2)
    (hload : ∀ atomDirections,
      atomDirections.length ≤ (k :: cycle.directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (cycle.loadJet atomDirections)
        (cycle.loadJet (q :: atomDirections)) (w q) U)
    (hgradient : ∀ j atomDirections,
      atomDirections.length ≤ (k :: cycle.directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (cycle.gradientJet j atomDirections)
        (cycle.gradientJet j (q :: atomDirections)) (w q) U) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.nextSource k) (cycle.nextSourceDerivative k q) (w q) U := by
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_order
    w a has cycle.loadJet cycle.gradientJet (k :: cycle.directions) q
      hload hgradient

/-- Exact-atom version of the successor-source derivative.  This avoids the
order-bound over-approximation when different direction words provide the
top derivatives occurring in a recursive source. -/
theorem nextSource_hasWeakLineDerivAtOnLocallyL2_of_atoms
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k q : Fin 2)
    (hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue cycle.loadJet cycle.gradientJet)
      (SourceAtom.next q) (w q)
      (equationSource w a (k :: cycle.directions))) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.nextSource k) (cycle.nextSourceDerivative k q) (w q) U := by
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms
    w a has cycle.loadJet cycle.gradientJet (k :: cycle.directions) q hatoms

/-- Differentiate the successor source with a newly extended finite jet.
Only local agreement of the undifferentiated source is required. -/
theorem nextSource_hasWeakLineDerivAtOnLocallyL2_using_of_atoms
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k q : Fin 2)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a (k :: cycle.directions)))
    (hsource : ∀ x ∈ U,
      SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (equationSource w a (k :: cycle.directions)) x =
        cycle.nextSource k x) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.nextSource k)
      (cycle.nextSourceDerivativeUsing loadJet gradientJet k q) (w q) U := by
  exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_atoms_congr
    w a has cycle.loadJet cycle.gradientJet loadJet gradientJet
      (k :: cycle.directions) q hatoms hsource

/-- Build the fresh finite source jet from one new load slice and a complete
H² level at the top order.  The conclusion supplies both exact atom weak
graphs and local equality with the old source representation. -/
theorem freshFiniteJet_sourceData
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state) (k : Fin 2)
    (topLevel : Level volume w (k :: cycle.directions).length)
    (nextLoad : Fin 2 → Plane → ℝ)
    (hload : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.loadJet (k :: cycle.directions)) (nextLoad q) (w q) U)
    (hgradientTop : ∀ j atomDirections
      (hlength : atomDirections.length = (k :: cycle.directions).length),
      Set.EqOn
        ((topLevel.state ⟨atomDirections, hlength⟩).gradient j)
        (cycle.gradientJet j atomDirections) U) :
    (∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue
        (finiteLoadExtension cycle.loadJet (k :: cycle.directions) nextLoad)
        (finiteGradientExtension w cycle.gradientJet topLevel))
      (SourceAtom.next q) (w q)
      (equationSource w a (k :: cycle.directions))) ∧
    Set.EqOn
      (SmoothLinearExpr.eval
        (atomValue
          (finiteLoadExtension cycle.loadJet (k :: cycle.directions) nextLoad)
          (finiteGradientExtension w cycle.gradientJet topLevel))
        (equationSource w a (k :: cycle.directions)))
      (cycle.nextSource k) U := by
  let topDirections := k :: cycle.directions
  let loadJet := finiteLoadExtension cycle.loadJet topDirections nextLoad
  let gradientJet := finiteGradientExtension w cycle.gradientJet topLevel
  have hatoms (q : Fin 2) : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a topDirections) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact (atomsSatisfy_equationSource_load_top w a topDirections).mono (by
      intro atom hatom
      cases atom with
      | load atomDirections =>
          change HasWeakLineDerivAtOnLocallyL2 volume
            (loadJet atomDirections) (loadJet (q :: atomDirections)) (w q) U
          change atomDirections.length ≤ topDirections.length ∧
            (atomDirections.length = topDirections.length →
              atomDirections = topDirections) at hatom
          by_cases htop : atomDirections.length = topDirections.length
          · have heq : atomDirections = topDirections := hatom.2 htop
            subst atomDirections
            have hbase := finiteLoadExtension_of_length_le
              cycle.loadJet topDirections nextLoad topDirections (le_refl _)
            rw [show loadJet topDirections = cycle.loadJet topDirections from hbase]
            rw [show loadJet (q :: topDirections) = nextLoad q by
              exact finiteLoadExtension_top
                cycle.loadJet topDirections nextLoad q]
            simpa [topDirections] using hload q
          · have hlower : atomDirections.length ≤ cycle.directions.length := by
              dsimp [topDirections] at hatom htop
              omega
            have hbase := finiteLoadExtension_of_length_le
              cycle.loadJet topDirections nextLoad atomDirections
              (hatom.1)
            have hnext := finiteLoadExtension_of_length_le
              cycle.loadJet topDirections nextLoad (q :: atomDirections) (by
                dsimp [topDirections]
                omega)
            rw [show loadJet atomDirections = cycle.loadJet atomDirections from hbase]
            rw [show loadJet (q :: atomDirections) =
                cycle.loadJet (q :: atomDirections) from hnext]
            exact (cycle.load_weak q atomDirections hlower).restrict
              (Set.subset_univ U)
      | gradient j atomDirections =>
          change HasWeakLineDerivAtOnLocallyL2 volume
            (gradientJet j atomDirections)
            (gradientJet j (q :: atomDirections)) (w q) U
          change atomDirections.length ≤ topDirections.length at hatom
          by_cases htop : atomDirections.length = topDirections.length
          · let topState := topLevel.state ⟨atomDirections, htop⟩
            have hlocal : HasWeakLineDerivAtOnLocallyL2 volume
                (topState.gradient j) (topState.hessian j q) (w q) U := by
              refine ⟨(topState.second j q).toOn, ?_⟩
              intro K _hK _hKU
              exact ⟨(topState.gradient_memLp j).restrict K,
                (topState.hessian_memLp j q).restrict K⟩
            rw [show gradientJet j atomDirections = topState.gradient j by
              exact finiteGradientExtension_top
                w cycle.gradientJet topLevel j atomDirections htop]
            rw [show gradientJet j (q :: atomDirections) =
                topState.hessian j q by
              exact finiteGradientExtension_next_top
                w cycle.gradientJet topLevel j q atomDirections htop]
            exact hlocal
          · have hlower : atomDirections.length ≤ cycle.directions.length := by
              dsimp [topDirections] at hatom htop
              omega
            have hlocal := (cycle.gradient_weak q j atomDirections hlower).restrict
              (Set.subset_univ U)
            have hbase : gradientJet j atomDirections =
                cycle.gradientJet j atomDirections := by
              apply finiteGradientExtension_of_length_lt
              dsimp [topDirections] at htop ⊢
              omega
            by_cases hboundary : atomDirections.length = cycle.directions.length
            · have htarget : (q :: atomDirections).length = topDirections.length := by
                dsimp [topDirections]
                simp [hboundary]
              rw [hbase]
              rw [show gradientJet j (q :: atomDirections) =
                  (topLevel.state ⟨q :: atomDirections, htarget⟩).gradient j by
                exact finiteGradientExtension_top
                  w cycle.gradientJet topLevel j (q :: atomDirections) htarget]
              exact hlocal.congr_on (fun _x _hx ↦ rfl)
                (fun _x hx ↦ (hgradientTop j (q :: atomDirections) htarget hx).symm)
            · have htargetLt : (q :: atomDirections).length < topDirections.length := by
                dsimp [topDirections]
                omega
              have htarget : gradientJet j (q :: atomDirections) =
                  cycle.gradientJet j (q :: atomDirections) :=
                finiteGradientExtension_of_length_lt
                  w cycle.gradientJet topLevel j (q :: atomDirections) htargetLt
              rw [hbase, htarget]
              exact hlocal)
  refine ⟨hatoms, ?_⟩
  apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
  exact (atomsSatisfy_equationSource_load_top w a topDirections).mono (by
    intro atom hatom
    cases atom with
    | load atomDirections =>
        change Set.EqOn (loadJet atomDirections)
          (cycle.loadJet atomDirections) U
        change atomDirections.length ≤ topDirections.length ∧
          (atomDirections.length = topDirections.length →
            atomDirections = topDirections) at hatom
        intro x _hx
        exact congrFun (finiteLoadExtension_of_length_le
          cycle.loadJet topDirections nextLoad atomDirections hatom.1) x
    | gradient j atomDirections =>
        change Set.EqOn (gradientJet j atomDirections)
          (cycle.gradientJet j atomDirections) U
        change atomDirections.length ≤ topDirections.length at hatom
        by_cases htop : atomDirections.length = topDirections.length
        · intro x hx
          rw [show gradientJet j atomDirections =
              (topLevel.state ⟨atomDirections, htop⟩).gradient j by
            exact finiteGradientExtension_top
              w cycle.gradientJet topLevel j atomDirections htop]
          exact hgradientTop j atomDirections htop hx
        · intro x _hx
          exact congrFun (finiteGradientExtension_of_length_lt
            w cycle.gradientJet topLevel j atomDirections (by
              exact Nat.lt_of_le_of_ne hatom htop)) x)

/-- Index-transported form of `freshFiniteJet_sourceData`, convenient when
the complete H² level is the canonical successor level of length `n + 1`. -/
theorem freshFiniteJet_sourceData_of_level
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state) (k : Fin 2)
    (topLevel : Level volume w m)
    (hlevel : (k :: cycle.directions).length = m)
    (nextLoad : Fin 2 → Plane → ℝ)
    (hload : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.loadJet (k :: cycle.directions)) (nextLoad q) (w q) U)
    (hgradientTop : ∀ j atomDirections
      (hlength : atomDirections.length = (k :: cycle.directions).length),
      Set.EqOn
        ((topLevel.state ⟨atomDirections, hlength.trans hlevel⟩).gradient j)
        (cycle.gradientJet j atomDirections) U) :
    (∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue
        (finiteLoadExtension cycle.loadJet (k :: cycle.directions) nextLoad)
        (finiteGradientExtension w cycle.gradientJet topLevel))
      (SourceAtom.next q) (w q)
      (equationSource w a (k :: cycle.directions))) ∧
    Set.EqOn
      (SmoothLinearExpr.eval
        (atomValue
          (finiteLoadExtension cycle.loadJet (k :: cycle.directions) nextLoad)
          (finiteGradientExtension w cycle.gradientJet topLevel))
        (equationSource w a (k :: cycle.directions)))
      (cycle.nextSource k) U := by
  subst m
  exact cycle.freshFiniteJet_sourceData k topLevel nextLoad hload hgradientTop

/-- On the plateau, the relative one-direction child level supplies exactly
the top gradient representatives of a cycle whose internal word is `[]`.
This removes all cross-word identifications from the reset-source case. -/
theorem oneDirectionChildLevel_gradient_eqOn_of_directions_eq_nil
    {n : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (word : DirectionWord n)
    (cycle : ParentCycleData w a (level.state word))
    (hdirections : cycle.directions = [])
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (j : Fin 2) (atomDirections : List (Fin 2))
    (hlength : atomDirections.length = 1) :
    Set.EqOn
      (((oneDirectionChildLevel w step word).state
        ⟨atomDirections, hlength⟩).gradient j)
      (cycle.gradientJet j atomDirections) Ueq := by
  cases atomDirections with
  | nil => simp at hlength
  | cons i tail =>
      have htailLength : tail.length = 0 := by
        simpa using hlength
      have htail : tail = [] := List.eq_nil_of_length_eq_zero htailLength
      subst tail
      intro x hx
      change ((step.succ volume w).state
          (DirectionWord.cons i word)).gradient j x =
        cycle.gradientJet j [i] x
      calc
        ((step.succ volume w).state
            (DirectionWord.cons i word)).gradient j x =
            (level.state word).hessian j i x :=
          step.succ_gradient_on_plateau volume w word i j (hplateau x hx)
        _ = cycle.gradientJet j [i] x := by
          have heq := cycle.hessian_eq j i
          rw [hdirections] at heq
          exact congrFun heq.symm x

/-- Couple the two immediate children of a reset parent to the first level of
the absolute gradient tower rooted at that parent.  The tower keeps the
parent's lower representatives and uses the child Hessians as its new top
layer. -/
def oneDirectionFiniteGradientLevelData_of_directions_eq_nil
    {n : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (word : DirectionWord n)
    (cycle : ParentCycleData w a (level.state word))
    (hdirections : cycle.directions = [])
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    { data : FiniteGradientLevelData 1 w (level.state word) Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (finiteGradientExtension w cycle.gradientJet
            (oneDirectionChildLevel w step word) j directions) Ueq } := by
  let base := FiniteGradientLevelData.base (U := Ueq) (level.state word)
  let childLevel := oneDirectionChildLevel w step word
  have hgradientTop : ∀ j directions
      (hlength : directions.length = 1),
      Set.EqOn ((childLevel.state ⟨directions, hlength⟩).gradient j)
        (base.jetData.jet j directions) Ueq := by
    intro j directions hlength
    cases directions with
    | nil => simp at hlength
    | cons i tail =>
        have htail : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          simpa using hlength
        subst tail
        intro x hx
        calc
          (childLevel.state ⟨[i], by simp⟩).gradient j x =
              cycle.gradientJet j [i] x :=
            cycle.oneDirectionChildLevel_gradient_eqOn_of_directions_eq_nil
              level step word hdirections hplateau j [i] (by simp) hx
          _ = (level.state word).hessian j i x := by
            have heq := cycle.hessian_eq j i
            rw [hdirections] at heq
            exact congrFun heq x
          _ = base.jetData.jet j [i] x := rfl
  let nextJet := base.jetData.succ childLevel.state hgradientTop
  let data : FiniteGradientLevelData 1 w (level.state word) Ueq :=
    { level := childLevel
      jetData := nextJet
      top_hessian_eq := by
        intro j q tail hlength
        exact FiniteGradientJetData.extend_next_top
          base.jetData childLevel.state j q tail hlength }
  refine ⟨data, ?_⟩
  intro j directions hlength
  cases directions with
  | nil =>
      intro x _hx
      change (level.state word).gradient j x = cycle.gradientJet j [] x
      have heq := cycle.gradient_eq j
      rw [hdirections] at heq
      exact congrFun heq.symm x
  | cons i tail =>
      cases tail with
      | nil =>
          intro x hx
          change (level.state word).hessian j i x =
            (childLevel.state ⟨[i], by simp⟩).gradient j x
          exact (hgradientTop j [i] (by simp) hx).symm
      | cons q tail =>
          have htail : tail = [] := by
            apply List.eq_nil_of_length_eq_zero
            simp only [List.length_cons] at hlength
            omega
          subst tail
          intro x _hx
          rfl

/-- Read the depth-`m` gradient jet of one actual child from any depth-`m+1`
absolute tower that still agrees with the canonical one-direction extension
through order two. -/
def childGradientJetDataOfAbsoluteBridge
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (word : DirectionWord n)
    (cycle : ParentCycleData w a (level.state word))
    (bridge : { data : FiniteGradientLevelData (m + 1) w
        (level.state word) Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (finiteGradientExtension w cycle.gradientJet
            (oneDirectionChildLevel w step word) j directions) Ueq })
    (k : Fin 2) :
    FiniteGradientJetData m w
      ((step.succ volume w).state (DirectionWord.cons k word)) Ueq :=
  bridge.1.jetData.rebaseAtOneOfEqOnTwo
    (finiteGradientExtension w cycle.gradientJet
      (oneDirectionChildLevel w step word)) bridge.2 k (by
        intro j i
        exact finiteGradientExtension_next_top
          w cycle.gradientJet (oneDirectionChildLevel w step word)
            j i [k] (by simp))

/-- To differentiate a successor source, all lower-order atom relations come
from the parent cycle.  It is enough to supply only the genuinely new top
order, locally on the successor plateau. -/
theorem nextSource_hasWeakLineDerivAtOnLocallyL2_of_topOrder
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k q : Fin 2)
    (hloadTop : ∀ atomDirections,
      atomDirections.length = (k :: cycle.directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (cycle.loadJet atomDirections)
        (cycle.loadJet (q :: atomDirections)) (w q) U)
    (hgradientTop : ∀ j atomDirections,
      atomDirections.length = (k :: cycle.directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (cycle.gradientJet j atomDirections)
        (cycle.gradientJet j (q :: atomDirections)) (w q) U) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.nextSource k) (cycle.nextSourceDerivative k q) (w q) U := by
  apply cycle.nextSource_hasWeakLineDerivAtOnLocallyL2_of_atoms has k q
  apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
  exact (atomsSatisfy_equationSource_order w a
    (k :: cycle.directions)).mono (by
      intro atom hatom
      cases atom with
      | load atomDirections =>
          by_cases hold : atomDirections.length ≤ cycle.directions.length
          · exact (cycle.load_weak q atomDirections hold).restrict
              (Set.subset_univ U)
          · exact hloadTop atomDirections (by
              simp only [List.length_cons] at hatom ⊢
              omega)
      | gradient j atomDirections =>
          by_cases hold : atomDirections.length ≤ cycle.directions.length
          · exact (cycle.gradient_weak q j atomDirections hold).restrict
              (Set.subset_univ U)
          · exact hgradientTop j atomDirections (by
              simp only [List.length_cons] at hatom ⊢
              omega))

/-- The only new top-order load atom in a successor source is the current
direction word itself.  Thus the remaining top-order family concerns only
gradient atoms, which are supplied across the finite weak-jet level. -/
theorem nextSource_hasWeakLineDerivAtOnLocallyL2_of_currentLoad_topGradient
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k q : Fin 2)
    (hloadCurrent : HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.loadJet (k :: cycle.directions))
      (cycle.loadJet (q :: k :: cycle.directions)) (w q) U)
    (hgradientTop : ∀ j atomDirections,
      atomDirections.length = (k :: cycle.directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (cycle.gradientJet j atomDirections)
        (cycle.gradientJet j (q :: atomDirections)) (w q) U) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.nextSource k) (cycle.nextSourceDerivative k q) (w q) U := by
  apply cycle.nextSource_hasWeakLineDerivAtOnLocallyL2_of_atoms has k q
  apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
  exact (atomsSatisfy_equationSource_load_top w a
    (k :: cycle.directions)).mono (by
      intro atom hatom
      cases atom with
      | load atomDirections =>
          by_cases hold : atomDirections.length ≤ cycle.directions.length
          · exact (cycle.load_weak q atomDirections hold).restrict
              (Set.subset_univ U)
          · have htop : atomDirections.length =
                (k :: cycle.directions).length := by
              have hbound := hatom.1
              simp only [List.length_cons] at hbound
              simp only [List.length_cons]
              omega
            rw [hatom.2 htop]
            exact hloadCurrent
      | gradient j atomDirections =>
          by_cases hold : atomDirections.length ≤ cycle.directions.length
          · exact (cycle.gradient_weak q j atomDirections hold).restrict
              (Set.subset_univ U)
          · exact hgradientTop j atomDirections (by
              simp only [List.length_cons] at hatom ⊢
              omega))

/-- Read one local gradient-atom derivative from any global H² state whose
gradient and Hessian agree with the chosen jet representatives on `U`. -/
theorem gradientAtom_hasWeakLineDerivAtOnLocallyL2_of_state_eqOn
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (other : GlobalWeakH2State volume w)
    (j q : Fin 2) (atomDirections : List (Fin 2))
    (hgradient : ∀ x ∈ U,
      other.gradient j x = cycle.gradientJet j atomDirections x)
    (hhessian : ∀ x ∈ U,
      other.hessian j q x = cycle.gradientJet j (q :: atomDirections) x) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.gradientJet j atomDirections)
      (cycle.gradientJet j (q :: atomDirections)) (w q) U := by
  have hlocal : HasWeakLineDerivAtOnLocallyL2 volume
      (other.gradient j) (other.hessian j q) (w q) U := by
    refine ⟨(other.second j q).toOn, ?_⟩
    intro K _hK _hKU
    exact ⟨(other.gradient_memLp j).restrict K,
      (other.hessian_memLp j q).restrict K⟩
  exact hlocal.congr_on hgradient hhessian

/-- Successor-source regularity from one new load derivative and a family of
top-order H² states.  The states may come from other direction words; only
their local identification with the present cycle is required. -/
theorem nextSource_hasWeakLineDerivAtOnLocallyL2_of_topStates
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k q : Fin 2)
    (hloadCurrent : HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.loadJet (k :: cycle.directions))
      (cycle.loadJet (q :: k :: cycle.directions)) (w q) U)
    (topState : ∀ atomDirections,
      atomDirections.length = (k :: cycle.directions).length →
        GlobalWeakH2State volume w)
    (hgradient : ∀ j atomDirections hlength x, x ∈ U →
      (topState atomDirections hlength).gradient j x =
        cycle.gradientJet j atomDirections x)
    (hhessian : ∀ j atomDirections hlength x, x ∈ U →
      (topState atomDirections hlength).hessian j q x =
        cycle.gradientJet j (q :: atomDirections) x) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.nextSource k) (cycle.nextSourceDerivative k q) (w q) U := by
  apply cycle.nextSource_hasWeakLineDerivAtOnLocallyL2_of_currentLoad_topGradient
    has k q hloadCurrent
  intro j atomDirections hlength
  exact cycle.gradientAtom_hasWeakLineDerivAtOnLocallyL2_of_state_eqOn
    (topState atomDirections hlength) j q atomDirections
    (hgradient j atomDirections hlength) (hhessian j atomDirections hlength)

/-- Level-valued specialization of `..._of_topStates`: every exact-length
top atom is read from the corresponding word of one finite H² level. -/
theorem nextSource_hasWeakLineDerivAtOnLocallyL2_of_level
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w} {m : ℕ}
    (cycle : ParentCycleData w a state)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k q : Fin 2)
    (topLevel : Level volume w m)
    (hlevel : (k :: cycle.directions).length = m)
    (hloadCurrent : HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.loadJet (k :: cycle.directions))
      (cycle.loadJet (q :: k :: cycle.directions)) (w q) U)
    (hgradient : ∀ j atomDirections
      (hlength : atomDirections.length = (k :: cycle.directions).length) x,
      x ∈ U →
      (topLevel.state ⟨atomDirections, hlength.trans hlevel⟩).gradient j x =
        cycle.gradientJet j atomDirections x)
    (hhessian : ∀ j atomDirections
      (hlength : atomDirections.length = (k :: cycle.directions).length) x,
      x ∈ U →
      (topLevel.state ⟨atomDirections, hlength.trans hlevel⟩).hessian j q x =
        cycle.gradientJet j (q :: atomDirections) x) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (cycle.nextSource k) (cycle.nextSourceDerivative k q) (w q) U := by
  exact cycle.nextSource_hasWeakLineDerivAtOnLocallyL2_of_topStates
    has k q hloadCurrent
    (fun atomDirections hlength ↦
      topLevel.state ⟨atomDirections, hlength.trans hlevel⟩)
    hgradient hhessian

/-- Differentiate the parent's genuine weak equation.  The conclusion is
the equation later transferred to the plateau of a relocalized child. -/
theorem differentiatedEquation
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k : Fin 2) :
    ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ cycle.gradientJet j (k :: cycle.directions)) i x) =
      ∫ x, φ x * cycle.nextSource k x := by
  have hG : ∀ j, MemLp (cycle.gradientJet j cycle.directions) 2 volume := by
    intro j
    rw [cycle.gradient_eq j]
    exact state.gradient_memLp j
  have hH : ∀ j i,
      MemLp (cycle.gradientJet j (i :: cycle.directions)) 2 volume := by
    intro j i
    rw [cycle.hessian_eq j i]
    exact state.hessian_memLp j i
  have hweak : ∀ j i, HasWeakLineDerivAt volume
      (cycle.gradientJet j cycle.directions)
      (cycle.gradientJet j (i :: cycle.directions)) (w i) := by
    intro j i
    rw [cycle.gradient_eq j, cycle.hessian_eq j i]
    exact state.second j i
  intro φ hφ hφc
  have heq := equation_contDiff_one w k a
    (fun j ↦ cycle.gradientJet j cycle.directions)
    (fun j i ↦ cycle.gradientJet j (i :: cycle.directions))
    cycle.currentSource (cycle.currentSourceDerivative k)
    hac has hG hH hweak cycle.source_memLp (cycle.sourceNext_memLp k)
    (cycle.currentSource_hasWeakLineDerivAt has k) cycle.equation
    φ (hφ.of_le (by norm_num)) hφc
  rw [show cycle.nextSource k = differentiatedSource w (w k) a
      (fun j ↦ cycle.gradientJet j cycle.directions)
      (fun j i ↦ cycle.gradientJet j (i :: cycle.directions))
      (cycle.currentSourceDerivative k) from
    eval_equationSource_cons w a cycle.loadJet cycle.gradientJet
      cycle.directions k]
  exact heq

/-- Local form of the differentiated equation for any global child state
whose gradient agrees with the uncut differentiated parent on the chosen
plateau.  Integrability is derived rather than carried as extra data. -/
theorem differentiatedEquationOnChild
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state child : GlobalWeakH2State volume w}
    (cycle : ParentCycleData w a state)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k : Fin 2)
    (hchild : ∀ x ∈ U, ∀ j,
      child.gradient j x =
        cycle.gradientJet j (k :: cycle.directions) x) :
    ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a child.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ cycle.nextSource k x * φ x) volume ∧
      (∫ x, ∑ i,
        flux a child.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, cycle.nextSource k x * φ x := by
  exact VariableEllipticPlateauEquation.equation_on_of_eqOn
    w a (fun j ↦ cycle.gradientJet j (k :: cycle.directions))
      child.gradient (cycle.nextSource k) hac has child.gradient_memLp
      (cycle.nextSource_memLp hac has k) hchild
      (cycle.differentiatedEquation hac has k)

/-- Minimal load jet for one gain cycle: the current load and its two weak
directional derivatives.  Deeper slots are irrelevant when `directions=[]`. -/
def baseLoadJet (ρ : Plane → ℝ) (R : Fin 2 → Plane → ℝ) :
    List (Fin 2) → Plane → ℝ
  | [] => ρ
  | [k] => R k
  | _ => 0

/-- Minimal gradient jet read directly from a global H² state. -/
def baseGradientJet (w : Fin 2 → Plane)
    (state : GlobalWeakH2State volume w) :
    Fin 2 → List (Fin 2) → Plane → ℝ
  | j, [] => state.gradient j
  | j, [i] => state.hessian j i
  | _, _ => 0

/-- A global weak H² state satisfying a divergence equation with a global
`W¹,²` load supplies all recursive data for one arbitrary-cycle gain.  This
constructor resets the internal source word to `[]`; it therefore does not
pretend that cutoff products retain the old differentiation history. -/
def ofBaseEquation (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (ρ : Plane → ℝ) (R : Fin 2 → Plane → ℝ)
    (hρ : MemLp ρ 2 volume) (hR : ∀ k, MemLp (R k) 2 volume)
    (hρweak : ∀ k, HasWeakLineDerivAt volume ρ (R k) (w k))
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a state.gradient i x) = ∫ x, φ x * ρ x) :
    ParentCycleData w a state where
  loadJet := baseLoadJet ρ R
  gradientJet := baseGradientJet w state
  directions := []
  gradient_eq := fun _ ↦ rfl
  hessian_eq := fun _ _ ↦ rfl
  load_weak := by
    intro k atomDirections hlength
    have hempty : atomDirections = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlength)
    subst atomDirections
    exact ⟨(hρweak k).toOn, fun K _hK _hKU ↦
      ⟨hρ.restrict K, (hR k).restrict K⟩⟩
  gradient_weak := by
    intro k j atomDirections hlength
    have hempty : atomDirections = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlength)
    subst atomDirections
    exact ⟨(state.second j k).toOn, fun K _hK _hKU ↦
      ⟨(state.gradient_memLp j).restrict K,
        (state.hessian_memLp j k).restrict K⟩⟩
  source_memLp := by
    simpa [equationSource, SmoothLinearExpr.eval, atomValue, baseLoadJet] using hρ
  sourceNext_memLp := by
    intro k
    simpa [equationSource, SmoothLinearExpr.eval, atomValue, baseLoadJet,
      SmoothLinearExpr.directionalDerivative, SourceAtom.next] using hR k
  equation := by
    intro φ hφ hφc
    simpa [equationSource, SmoothLinearExpr.eval, atomValue,
      baseGradientJet, baseLoadJet] using
      hequation φ hφ hφc

/-- A genuine global divergence equation whose load has a finite global weak
jet is load-ready to that same depth.  Unlike coefficient localization, this
constructor introduces no cutoff commutator and therefore requires no higher
derivatives of the unknown gradient. -/
def ofBaseEquationFiniteReady (m : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (hloadMem : ∀ directions, directions.length ≤ m + 1 →
      MemLp (loadJet directions) 2 volume)
    (hload : ∀ q directions, directions.length ≤ m →
      HasWeakLineDerivAt volume
        (loadJet directions) (loadJet (q :: directions)) (w q))
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a state.gradient i x) = ∫ x, φ x * loadJet [] x) :
    LoadReadyCycleData m w a state := by
  let cycle : ParentCycleData w a state :=
    { loadJet := loadJet
      gradientJet := baseGradientJet w state
      directions := []
      gradient_eq := fun _ ↦ rfl
      hessian_eq := fun _ _ ↦ rfl
      load_weak := by
        intro q directions hlength
        have hempty : directions = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlength)
        subst directions
        refine ⟨(hload q [] (by simp)).toOn, ?_⟩
        intro K _ _
        exact ⟨(hloadMem [] (by simp)).restrict K,
          (hloadMem [q] (by simp)).restrict K⟩
      gradient_weak := by
        intro q j directions hlength
        have hempty : directions = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlength)
        subst directions
        refine ⟨(state.second j q).toOn, ?_⟩
        intro K _ _
        exact ⟨(state.gradient_memLp j).restrict K,
          (state.hessian_memLp j q).restrict K⟩
      source_memLp := by
        simpa [equationSource, SmoothLinearExpr.eval, atomValue,
          baseGradientJet] using hloadMem [] (by simp)
      sourceNext_memLp := by
        intro q
        simpa [equationSource, SmoothLinearExpr.eval, atomValue,
          baseGradientJet, SmoothLinearExpr.directionalDerivative,
          SourceAtom.next] using hloadMem [q] (by simp)
      equation := by
        intro φ hφ hφc
        simpa [equationSource, SmoothLinearExpr.eval, atomValue,
          baseGradientJet] using hequation φ hφ hφc }
  exact
    { cycle := cycle
      directions_eq_nil := rfl
      load_ready := by
        intro q directions hlength
        exact ⟨(hload q directions hlength).toOn, fun K _ _ ↦
          ⟨(hloadMem directions (hlength.trans (by omega))).restrict K,
            (hloadMem (q :: directions) (by
              simp only [List.length_cons]
              omega)).restrict K⟩⟩ }

/-- Localize a physical equation by a compact coefficient cutoff and package
the resulting global equation as one parent cycle.  The cutoff commutator is
the actual new load, and its weak derivatives are constructed from the old
load derivatives and the state's Hessian. -/
def ofLocalizedEquation {U : Set Plane} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (r : Plane → ℝ) (R : Fin 2 → Plane → ℝ)
    (hr : MemLp r 2 volume) (hR : ∀ k, MemLp (R k) 2 volume)
    (hrweak : ∀ k, HasWeakLineDerivAt volume r (R k) (w k))
    (horig : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ r x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, r x * φ x) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  let ρ := VariableEllipticCutoffSource.source χ r a state.gradient w
  let dρ : Fin 2 → Plane → ℝ := fun k ↦
    VariableEllipticCutoffSource.derivative χ r (R k) a state.gradient
      (fun j ↦ state.hessian j k) w k
  have hρ : MemLp ρ 2 volume :=
    VariableEllipticCutoffSource.source_memLp χ r a state.gradient w
      hχ hχc hac has hr state.gradient_memLp
  have hdρ : ∀ k, MemLp (dρ k) 2 volume := by
    intro k
    exact VariableEllipticCutoffSource.derivative_memLp
      χ r (R k) a state.gradient (fun j ↦ state.hessian j k) w k
      hχ hχc hac has hr (hR k) state.gradient_memLp
      (fun j ↦ state.hessian_memLp j k)
  have hρweak : ∀ k, HasWeakLineDerivAt volume ρ (dρ k) (w k) := by
    intro k
    exact VariableEllipticCutoffSource.hasWeakLineDerivAt
      χ r (R k) a state.gradient (fun j ↦ state.hessian j k) w k
      hχ hχc hac has hr (hR k) state.gradient_memLp
      (fun j ↦ state.hessian_memLp j k) (hrweak k)
      (fun j ↦ state.second j k)
  have hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux (VariableEllipticCutoffSource.coefficient χ a)
          state.gradient i x) = ∫ x, φ x * ρ x := by
    intro φ hφ hφc
    exact VariableEllipticCutoffSource.equation
      χ r a state.gradient w hχ hχc hχU hac has hr
      state.gradient_memLp horig φ hφ hφc
  exact ofBaseEquation w
    (VariableEllipticCutoffSource.coefficient χ a) state ρ dρ
    hρ hdρ hρweak hequation

/-- Localize an equation when the weak derivative of its load is available
only compact-locally.  This is the noncircular successor constructor: the
coefficient cutoff globalizes the fresh local source derivative before the
next whole-plane elliptic cycle. -/
def ofLocalizedEquationLocalDerivative {U : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (r : Plane → ℝ) (R : Fin 2 → Plane → ℝ)
    (hr : MemLp r 2 volume)
    (hrweak : ∀ k, HasWeakLineDerivAtOnLocallyL2
      volume r (R k) (w k) U)
    (horig : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ r x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, r x * φ x) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  let ρ := VariableEllipticCutoffSource.source χ r a state.gradient w
  let dρ : Fin 2 → Plane → ℝ := fun k ↦
    VariableEllipticCutoffSource.derivative χ r (R k) a state.gradient
      (fun j ↦ state.hessian j k) w k
  have hlocalized (k : Fin 2) :
      MemLp ρ 2 volume ∧ MemLp (dρ k) 2 volume ∧
        HasWeakLineDerivAt volume ρ (dρ k) (w k) := by
    exact VariableEllipticCutoffSource.source_hasWeakLineDerivAt_of_local
      χ r (R k) a state.gradient (fun j ↦ state.hessian j k) w k
      hχ hχc hχU hac has hr state.gradient_memLp
      (fun j ↦ state.hessian_memLp j k) (hrweak k)
      (fun j ↦ state.second j k)
  have hρ : MemLp ρ 2 volume := (hlocalized 0).1
  have hdρ : ∀ k, MemLp (dρ k) 2 volume := fun k ↦ (hlocalized k).2.1
  have hρweak : ∀ k, HasWeakLineDerivAt volume ρ (dρ k) (w k) :=
    fun k ↦ (hlocalized k).2.2
  have hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux (VariableEllipticCutoffSource.coefficient χ a)
          state.gradient i x) = ∫ x, φ x * ρ x := by
    intro φ hφ hφc
    exact VariableEllipticCutoffSource.equation
      χ r a state.gradient w hχ hχc hχU hac has hr
      state.gradient_memLp horig φ hφ hφc
  exact ofBaseEquation w
    (VariableEllipticCutoffSource.coefficient χ a) state ρ dρ
    hρ hdρ hρweak hequation

/-- Localize an equation while retaining the explicit second load layer and
the local third columns in its finite jets.  The result is immediately ready
for the next reset-source successor assembly. -/
def ofLocalizedEquationLocalSecondDerivative {U : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (r : Plane → ℝ) (R : Fin 2 → Plane → ℝ)
    (S : Fin 2 → Fin 2 → Plane → ℝ)
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U)
    (hr : MemLp r 2 volume)
    (hrweak : ∀ k, HasWeakLineDerivAtOnLocallyL2
      volume r (R k) (w k) U)
    (hRweak : ∀ k q, HasWeakLineDerivAtOnLocallyL2
      volume (R k) (S k q) (w q) U)
    (horig : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ r x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, r x * φ x) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  let rawLoad := secondLoadJet r R S
  let rawGradient := localThirdGradientJet state columns
  let loadJet := VariableEllipticCutoffSourceExpression.localizedLoadJet
    χ w a rawLoad rawGradient
  have hload0 : loadJet [] =
      VariableEllipticCutoffSource.source χ r a state.gradient w := by
    simpa [loadJet, rawLoad, rawGradient,
      VariableEllipticCutoffSourceExpression.localizedLoadJet,
      VariableEllipticCutoffSourceExpression.cutoffLoadJet,
      SmoothLinearExpr.iteratedDirectionalDerivative,
      secondLoadJet, localThirdGradientJet] using
        (VariableEllipticCutoffSourceExpression.eval_cutoffSourceExpression
          χ w a rawLoad rawGradient)
  have hlocalized0 (k : Fin 2) :
      MemLp (loadJet []) 2 volume ∧ MemLp (loadJet [k]) 2 volume ∧
        HasWeakLineDerivAt volume (loadJet []) (loadJet [k]) (w k) := by
    apply VariableEllipticCutoffSourceExpression.localizedLoadJet_globalize_step
      χ w a hχ hχc hχU has rawLoad rawGradient [] k
    · intro atomDirections hatom
      have hempty : atomDirections = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hatom)
      subst atomDirections
      simpa [rawLoad, secondLoadJet] using hrweak k
    · intro j atomDirections hatom
      have hempty : atomDirections = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hatom)
      subst atomDirections
      change HasWeakLineDerivAtOnLocallyL2 volume
        (state.gradient j) (state.hessian j k) (w k) U
      refine ⟨(state.second j k).toOn, ?_⟩
      intro K _hK _hKU
      exact ⟨(state.gradient_memLp j).restrict K,
        (state.hessian_memLp j k).restrict K⟩
  let cycle : ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
    { loadJet := loadJet
      gradientJet := rawGradient
      directions := []
      gradient_eq := by
        intro j
        rfl
      hessian_eq := by
        intro j i
        rfl
      load_weak := by
        intro k atomDirections hatom
        have hempty : atomDirections = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hatom)
        subst atomDirections
        refine ⟨(hlocalized0 k).2.2.toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(hlocalized0 k).1.restrict K,
          (hlocalized0 k).2.1.restrict K⟩
      gradient_weak := by
        intro k j atomDirections hatom
        have hempty : atomDirections = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hatom)
        subst atomDirections
        refine ⟨(state.second j k).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(state.gradient_memLp j).restrict K,
          (state.hessian_memLp j k).restrict K⟩
      source_memLp := by
        simpa [equationSource, SmoothLinearExpr.eval, atomValue] using
          (hlocalized0 0).1
      sourceNext_memLp := by
        intro k
        simpa [equationSource, SmoothLinearExpr.eval, atomValue,
          SmoothLinearExpr.directionalDerivative, SourceAtom.next] using
            (hlocalized0 k).2.1
      equation := by
        intro φ hφ hφc
        have heq := VariableEllipticCutoffSource.equation
          χ r a state.gradient w hχ hχc hχU hac has hr
          state.gradient_memLp horig φ hφ hφc
        simpa [equationSource, SmoothLinearExpr.eval, atomValue,
          rawGradient, localThirdGradientJet, hload0] using heq }
  refine { cycle := cycle, directions_eq_nil := rfl, load_second := ?_ }
  intro k q
  have hglobal := localizedFirstLoad_globalize
    χ a hχ hχc hχU has state columns r R S hrweak hRweak k q
  change HasWeakLineDerivAtOnLocallyL2 volume
    (loadJet [k]) (loadJet [q, k]) (w q) Set.univ
  refine ⟨hglobal.2.2.toOn, ?_⟩
  intro K _hK _hKU
  exact ⟨hglobal.1.restrict K, hglobal.2.1.restrict K⟩

/-- Arbitrary finite-depth version of the ready cutoff construction.  Local
raw load and gradient graphs through depth `m` are globalized slot by slot by
the compact cutoff; the resulting reset cycle retains exactly that finite
load readiness. -/
def ofLocalizedEquationFiniteReady {U : Set Plane}
    (m : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (rawLoad : List (Fin 2) → Plane → ℝ)
    (rawGradient : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hGstate : ∀ j, rawGradient j [] = state.gradient j)
    (hHstate : ∀ j i, rawGradient j [i] = state.hessian j i)
    (hload : ∀ q atomDirections,
      atomDirections.length ≤ m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (rawLoad atomDirections) (rawLoad (q :: atomDirections)) (w q) U)
    (hgradient : ∀ q j atomDirections,
      atomDirections.length ≤ m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (rawGradient j atomDirections)
        (rawGradient j (q :: atomDirections)) (w q) U)
    (hr : MemLp (rawLoad []) 2 volume)
    (horig : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ rawLoad [] x * φ x) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, rawLoad [] x * φ x) :
    LoadReadyCycleData m w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  let loadJet := VariableEllipticCutoffSourceExpression.localizedLoadJet
    χ w a rawLoad rawGradient
  have hglobal (directions : List (Fin 2)) (q : Fin 2)
      (hlength : directions.length ≤ m) :
      MemLp (loadJet directions) 2 volume ∧
        MemLp (loadJet (q :: directions)) 2 volume ∧
        HasWeakLineDerivAt volume
          (loadJet directions) (loadJet (q :: directions)) (w q) := by
    apply VariableEllipticCutoffSourceExpression.localizedLoadJet_globalize_step
      χ w a hχ hχc hχU has rawLoad rawGradient directions q
    · intro atomDirections hatom
      exact hload q atomDirections (hatom.trans hlength)
    · intro j atomDirections hatom
      exact hgradient q j atomDirections (hatom.trans hlength)
  have hload0 : loadJet [] =
      VariableEllipticCutoffSource.source χ (rawLoad []) a
        (fun j ↦ rawGradient j []) w := by
    simpa [loadJet,
      VariableEllipticCutoffSourceExpression.localizedLoadJet,
      VariableEllipticCutoffSourceExpression.cutoffLoadJet,
      SmoothLinearExpr.iteratedDirectionalDerivative] using
        (VariableEllipticCutoffSourceExpression.eval_cutoffSourceExpression
          χ w a rawLoad rawGradient)
  let cycle : ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
    { loadJet := loadJet
      gradientJet := rawGradient
      directions := []
      gradient_eq := hGstate
      hessian_eq := hHstate
      load_weak := by
        intro q atomDirections hatom
        have hempty : atomDirections = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hatom)
        subst atomDirections
        refine ⟨(hglobal [] q (Nat.zero_le m)).2.2.toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(hglobal [] q (Nat.zero_le m)).1.restrict K,
          (hglobal [] q (Nat.zero_le m)).2.1.restrict K⟩
      gradient_weak := by
        intro q j atomDirections hatom
        have hempty : atomDirections = [] :=
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hatom)
        subst atomDirections
        rw [hGstate j, hHstate j q]
        refine ⟨(state.second j q).toOn, ?_⟩
        intro K _hK _hKU
        exact ⟨(state.gradient_memLp j).restrict K,
          (state.hessian_memLp j q).restrict K⟩
      source_memLp := by
        simpa [equationSource, SmoothLinearExpr.eval, atomValue] using
          (hglobal [] 0 (Nat.zero_le m)).1
      sourceNext_memLp := by
        intro q
        simpa [equationSource, SmoothLinearExpr.eval, atomValue,
          SmoothLinearExpr.directionalDerivative, SourceAtom.next] using
            (hglobal [] q (Nat.zero_le m)).2.1
      equation := by
        intro φ hφ hφc
        have hGmem : ∀ j, MemLp (rawGradient j []) 2 volume := by
          intro j
          rw [hGstate j]
          exact state.gradient_memLp j
        have horig' : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
            HasCompactSupport φ → tsupport φ ⊆ U →
            Integrable (fun x ↦ ∑ i,
              flux a (fun j ↦ rawGradient j []) i x *
                fderiv ℝ φ x (w i)) volume ∧
            Integrable (fun x ↦ rawLoad [] x * φ x) volume ∧
            (∫ x, ∑ i, flux a (fun j ↦ rawGradient j []) i x *
                fderiv ℝ φ x (w i)) =
              ∫ x, rawLoad [] x * φ x := by
          intro test htest htestc htestU
          simpa only [hGstate] using horig test htest htestc htestU
        have heq := VariableEllipticCutoffSource.equation
          χ (rawLoad []) a (fun j ↦ rawGradient j []) w
          hχ hχc hχU hac has hr hGmem horig' φ hφ hφc
        simpa [equationSource, SmoothLinearExpr.eval, atomValue,
          hload0] using heq }
  refine { cycle := cycle, directions_eq_nil := rfl, load_ready := ?_ }
  intro q atomDirections hlength
  have hg := hglobal atomDirections q hlength
  change HasWeakLineDerivAtOnLocallyL2 volume
    (loadJet atomDirections) (loadJet (q :: atomDirections)) (w q) Set.univ
  refine ⟨hg.2.2.toOn, ?_⟩
  intro K _hK _hKU
  exact ⟨hg.1.restrict K, hg.2.1.restrict K⟩

/-- Harmonic specialization of the second-ready constructor.  The complete
raw load jet is zero, so all of its first and second weak graphs are proved
internally; only the genuine local homogeneous equation and the analytic
third columns remain as inputs. -/
def ofLocalizedHarmonicEquationSecondReady {U : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U)
    (horig : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) = 0) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  let zeroLocal (q : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (0 : Plane → ℝ) (0 : Plane → ℝ) (w q) U :=
    ⟨(hasWeakLineDerivAt_const (μ := volume) 0 (w q)).toOn,
      fun K _hK _hKU ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
  apply ofLocalizedEquationLocalSecondDerivative
    w a state χ hχ hχc hχU hac has
      (0 : Plane → ℝ) (fun _ ↦ 0) (fun _ _ ↦ 0) columns MemLp.zero
      (fun q ↦ zeroLocal q) (fun _ q ↦ zeroLocal q)
  intro φ hφ hφc hφU
  refine ⟨(horig φ hφ hφc hφU).1, ?_, ?_⟩
  · simp
  · simpa using (horig φ hφ hφc hφU).2

/-- Arbitrary finite-depth harmonic base.  Since every raw load derivative
is zero, readiness of depth `m` reduces exactly to a finite local gradient
jet through that depth. -/
def ofLocalizedHarmonicEquationFiniteReady {U : Set Plane}
    (m : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (rawGradient : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hGstate : ∀ j, rawGradient j [] = state.gradient j)
    (hHstate : ∀ j i, rawGradient j [i] = state.hessian j i)
    (hgradient : ∀ q j atomDirections,
      atomDirections.length ≤ m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (rawGradient j atomDirections)
        (rawGradient j (q :: atomDirections)) (w q) U)
    (horig : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) = 0) :
    LoadReadyCycleData m w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  let zeroLocal (q : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (0 : Plane → ℝ) (0 : Plane → ℝ) (w q) U :=
    ⟨(hasWeakLineDerivAt_const (μ := volume) 0 (w q)).toOn,
      fun K _hK _hKU ↦ ⟨MemLp.zero.restrict K, MemLp.zero.restrict K⟩⟩
  apply ofLocalizedEquationFiniteReady m w a state χ hχ hχc hχU hac has
    (fun _ _ ↦ 0) rawGradient hGstate hHstate
    (fun q _atomDirections _hlength ↦ zeroLocal q) hgradient MemLp.zero
  intro φ hφ hφc hφU
  refine ⟨(horig φ hφ hφc hφU).1, ?_, ?_⟩
  · simp
  · simpa using (horig φ hφ hφc hφU).2

/-- Harmonic finite readiness packaged directly from a finite gradient-jet
object. -/
def ofLocalizedHarmonicEquationFiniteReadyOfGradientData {U : Set Plane}
    (m : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (gradientData : FiniteGradientJetData m w state U)
    (horig : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) = 0) :
    LoadReadyCycleData m w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
  ofLocalizedHarmonicEquationFiniteReady
    m w a state χ hχ hχc hχU hac has gradientData.jet
      gradientData.gradient_eq gradientData.hessian_eq
      gradientData.weak horig

/-- Package an arbitrary differentiated localized equation.  The entire load
jet is generated from the raw load/gradient atoms by
`VariableEllipticCutoffSourceExpression`; only the finite atoms through the
current word length are required. -/
def ofLocalizedSourceExpression (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (directions : List (Fin 2))
    (hGstate : ∀ j, gradientJet j directions = state.gradient j)
    (hHstate : ∀ j i,
      gradientJet j (i :: directions) = state.hessian j i)
    (hload : ∀ k atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (k :: atomDirections)) (w k) Set.univ)
    (hgradient : ∀ k j atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (k :: atomDirections)) (w k) Set.univ)
    (hsource : MemLp
      (VariableEllipticCutoffSourceExpression.localizedEquationSource
        χ w a loadJet gradientJet directions) 2 volume)
    (hsourceNext : ∀ k, MemLp
      (VariableEllipticCutoffSourceExpression.localizedEquationSourceDerivative
        χ w a loadJet gradientJet directions k) 2 volume)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux (VariableEllipticCutoffSource.coefficient χ a)
          (fun j ↦ gradientJet j directions) i x) =
      ∫ x, φ x *
        VariableEllipticCutoffSourceExpression.localizedEquationSource
          χ w a loadJet gradientJet directions x) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state where
  loadJet := VariableEllipticCutoffSourceExpression.localizedLoadJet
    χ w a loadJet gradientJet
  gradientJet := gradientJet
  directions := directions
  gradient_eq := hGstate
  hessian_eq := hHstate
  load_weak := by
    intro k atomDirections hatom
    have hcut :=
      VariableEllipticCutoffSourceExpression.cutoffLoadJet_hasWeakLineDerivAtOnLocallyL2
        χ w a hχ has loadJet gradientJet atomDirections.reverse k
        (fun rawDirections hraw ↦ hload k rawDirections (by
          rw [List.length_reverse] at hraw
          exact hraw.trans hatom))
        (fun j rawDirections hraw ↦ hgradient k j rawDirections (by
          rw [List.length_reverse] at hraw
          exact hraw.trans hatom))
    simpa only [VariableEllipticCutoffSourceExpression.localizedLoadJet,
      List.reverse_cons] using hcut
  gradient_weak := hgradient
  source_memLp := hsource
  sourceNext_memLp := hsourceNext
  equation := hequation

/-- Package a differentiated localized equation when the raw load jet is
known only on the cutoff domain.  The compact cutoff globalizes every
localized-load derivative actually used by the finite source word.  The
gradient jet remains global because it records the already constructed weak
Sobolev level. -/
def ofLocalizedSourceExpressionLocalLoad {U : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (directions : List (Fin 2))
    (hGstate : ∀ j, gradientJet j directions = state.gradient j)
    (hHstate : ∀ j i,
      gradientJet j (i :: directions) = state.hessian j i)
    (hload : ∀ k atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (k :: atomDirections)) (w k) U)
    (hgradient : ∀ k j atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (k :: atomDirections)) (w k) Set.univ)
    (hsource : MemLp
      (VariableEllipticCutoffSourceExpression.localizedEquationSource
        χ w a loadJet gradientJet directions) 2 volume)
    (hsourceNext : ∀ k, MemLp
      (VariableEllipticCutoffSourceExpression.localizedEquationSourceDerivative
        χ w a loadJet gradientJet directions k) 2 volume)
    (hequation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux (VariableEllipticCutoffSource.coefficient χ a)
          (fun j ↦ gradientJet j directions) i x) =
      ∫ x, φ x *
        VariableEllipticCutoffSourceExpression.localizedEquationSource
          χ w a loadJet gradientJet directions x) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state where
  loadJet := VariableEllipticCutoffSourceExpression.localizedLoadJet
    χ w a loadJet gradientJet
  gradientJet := gradientJet
  directions := directions
  gradient_eq := hGstate
  hessian_eq := hHstate
  load_weak := by
    intro k atomDirections hatom
    have hglobal :=
      VariableEllipticCutoffSourceExpression.cutoffLoadJet_globalize_step
        χ w a hχ hχc hχU has loadJet gradientJet atomDirections.reverse k
        (fun rawDirections hraw ↦ hload k rawDirections (by
          rw [List.length_reverse] at hraw
          exact hraw.trans hatom))
        (fun j rawDirections hraw ↦
          (hgradient k j rawDirections (by
            rw [List.length_reverse] at hraw
            exact hraw.trans hatom)).restrict (Set.subset_univ U))
    refine ⟨?_, ?_⟩
    · simpa only [VariableEllipticCutoffSourceExpression.localizedLoadJet,
        List.reverse_cons] using hglobal.2.2.toOn
    · intro K _hK _hKuniv
      refine ⟨?_, ?_⟩
      · simpa only [VariableEllipticCutoffSourceExpression.localizedLoadJet]
          using hglobal.1.restrict K
      · simpa only [VariableEllipticCutoffSourceExpression.localizedLoadJet,
          List.reverse_cons] using hglobal.2.1.restrict K
  gradient_weak := hgradient
  source_memLp := hsource
  sourceNext_memLp := hsourceNext
  equation := hequation

end ParentCycleData

/-- The triangular recursion state visible from the original parent level:
an actual look-ahead chain of length `m` together with matching depth-`m`
readiness on the first successor level.  The coefficient matrix is explicit
because every diagonal relocalization changes it by a compact cutoff. -/
structure SuccessorReadyLookahead
    (m : ℕ) (w : Fin 2 → Plane) (Ueq : Set Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ) {n : ℕ}
    (base : Level volume w (n + 1)) where
  top : Level volume w (n + (1 + m))
  chain : GlobalPlateauStepChain w Ueq (n := n) (r := 1)
    base m top
  ready : ∀ child : DirectionWord (n + 1),
    LoadReadyCycleData m w a (base.state child)

/-- Head-first form of the same triangular recursion state.  Its chain is
oriented for terminal-equation induction; readiness is still attached to the
actual first successor level and to the explicitly scheduled coefficient. -/
structure ForwardSuccessorReadyLookahead
    (m : ℕ) (w : Fin 2 → Plane) (Ueq : Set Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ) {n : ℕ}
    (base : Level volume w (n + 1)) where
  chain : ForwardPlateauStepChain w Ueq base m
  ready : ∀ child : DirectionWord (n + 1),
    LoadReadyCycleData m w a (base.state child)

/-- A local divergence equation together with the first finite load layer.
Unlike a flattened parent cycle, this object retains the source provenance
needed to upgrade the same state after the next analytic columns appear. -/
structure LocalEquationFirstJet
    (w : Fin 2 → Plane) (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w) (U : Set Plane) where
  loadJet : List (Fin 2) → Plane → ℝ
  gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ
  directions : List (Fin 2)
  source : Plane → ℝ
  sourceDerivative : Fin 2 → Plane → ℝ
  source_eqOn : Set.EqOn
    (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (equationSource w a directions)) source U
  sourceDerivative_eq : ∀ q, sourceDerivative q =
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next q) (w q) (equationSource w a directions))
  source_memLp : MemLp source 2 volume
  source_weak : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
    source (sourceDerivative q) (w q) U
  equation : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    tsupport φ ⊆ U →
    Integrable (fun x ↦ ∑ i,
      flux a state.gradient i x * fderiv ℝ φ x (w i)) volume ∧
    Integrable (fun x ↦ source x * φ x) volume ∧
    (∫ x, ∑ i, flux a state.gradient i x * fderiv ℝ φ x (w i)) =
      ∫ x, source x * φ x

namespace LocalEquationFirstJet

/-- Restrict a retained local equation and its first source layer to a
smaller domain.  All global representatives are kept unchanged. -/
def restrict
    {U V : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U) (hVU : V ⊆ U) :
    LocalEquationFirstJet w a state V where
  loadJet := data.loadJet
  gradientJet := data.gradientJet
  directions := data.directions
  source := data.source
  sourceDerivative := data.sourceDerivative
  source_eqOn := data.source_eqOn.mono hVU
  sourceDerivative_eq := data.sourceDerivative_eq
  source_memLp := data.source_memLp
  source_weak := fun q ↦ (data.source_weak q).restrict hVU
  equation := by
    intro φ hφ hφc hφV
    exact data.equation φ hφ hφc (hφV.trans hVU)

/-- Differentiate a retained local equation without first globalizing it by
an interior cutoff, then transfer the result to any global child whose
gradient is the parent Hessian column almost everywhere on the same open
domain. -/
theorem differentiatedEquationOnChildAE
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state child : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U) (hU : IsOpen U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k : Fin 2)
    (hR : MemLp (data.sourceDerivative k) 2 volume)
    (hchild : ∀ᵐ x ∂volume, x ∈ U → ∀ j,
      child.gradient j x = state.hessian j k x) :
    ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a child.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ differentiatedSource w (w k) a state.gradient
        state.hessian (data.sourceDerivative k) x * φ x) volume ∧
      (∫ x, ∑ i,
        flux a child.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, differentiatedSource w (w k) a state.gradient
          state.hessian (data.sourceDerivative k) x * φ x := by
  have horig : ∀ ψ : Plane → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) *
        flux a state.gradient i x) = ∫ x, ψ x * data.source x := by
    intro ψ hψ hψc hψU
    have he := data.equation ψ hψ hψc hψU
    have hdψ (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ ψ x (w i)) 2 volume :=
      ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hψc.fderiv_apply (𝕜 := ℝ) (w i))
    have hterm (i : Fin 2) : Integrable
        (fun x ↦ flux a state.gradient i x * fderiv ℝ ψ x (w i)) volume :=
      (flux_memLp a state.gradient hac has state.gradient_memLp i).integrable_mul
        (hdψ i)
    calc
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) *
          flux a state.gradient i x) =
          ∑ i : Fin 2, ∫ x, flux a state.gradient i x *
            fderiv ℝ ψ x (w i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _
      _ = ∫ x, ∑ i : Fin 2, flux a state.gradient i x *
          fderiv ℝ ψ x (w i) := by
        rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
      _ = ∫ x, data.source x * ψ x := he.2.2
      _ = ∫ x, ψ x * data.source x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _
  have hparent : ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ state.hessian j k) i x) =
        ∫ x, φ x * differentiatedSource w (w k) a state.gradient
          state.hessian (data.sourceDerivative k) x := by
    intro φ hφ hφc hφU
    exact equationOn_contDiff_one w k U hU a state.gradient state.hessian
      data.source (data.sourceDerivative k) hac has state.gradient_memLp
      state.hessian_memLp state.second data.source_memLp hR
      (data.source_weak k).1 horig φ (hφ.of_le (by norm_num)) hφc hφU
  exact VariableEllipticPlateauEquation.equation_on_of_aeEqOn
    w a (fun j ↦ state.hessian j k) child.gradient
      (differentiatedSource w (w k) a state.gradient state.hessian
        (data.sourceDerivative k)) hac has child.gradient_memLp
      (differentiatedSource_memLp w (w k) a state.gradient state.hessian
        (data.sourceDerivative k) hac has state.gradient_memLp
          state.hessian_memLp hR)
      hchild hparent

/-- Local-coefficient form of `differentiatedEquationOnChildAE`.  It uses
only `C²` regularity of the coefficient on the open equation domain and
compact-local `L²` control of the differentiated source.  This is the form
that applies to genuine boundary-chart coefficients without choosing an
unrelated smooth continuation across the seam. -/
theorem differentiatedEquationOnChildAELocal
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state child : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U) (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) U) (k : Fin 2)
    (hchild : ∀ᵐ x ∂volume, x ∈ U → ∀ j,
      child.gradient j x = state.hessian j k x) :
    ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a child.gradient i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ differentiatedSource w (w k) a state.gradient
        state.hessian (data.sourceDerivative k) x * φ x) volume ∧
      (∫ x, ∑ i,
        flux a child.gradient i x * fderiv ℝ φ x (w i)) =
        ∫ x, differentiatedSource w (w k) a state.gradient
          state.hessian (data.sourceDerivative k) x * φ x := by
  have hstate (j i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (state.gradient j) (state.hessian j i) (w i) U :=
    (state.second j i).toOnLocallyL2
      (state.gradient_memLp j) (state.hessian_memLp j i)
  have horig : ∀ ψ : Plane → ℝ, ContDiff ℝ 2 ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) *
        flux a state.gradient i x) = ∫ x, ψ x * data.source x := by
    intro ψ hψ hψc hψU
    have he := data.equation ψ hψ hψc hψU
    have hflux (i : Fin 2) : MemLp (flux a state.gradient i) 2
        (volume.restrict (tsupport ψ)) := by
      have hmul (j : Fin 2) :=
        WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
          ((state.gradient_memLp j).restrict (tsupport ψ)) hψc
            (((ha i j).continuousOn).mono hψU)
      have hs := (hmul 0).add (hmul 1)
      convert hs using 1
      ext x
      simp only [flux, Fin.sum_univ_two, Pi.add_apply]
    have hterm (i : Fin 2) : Integrable
        (fun x ↦ flux a state.gradient i x * fderiv ℝ ψ x (w i)) volume :=
      WeakC1Tests.integrable_mul_fderiv_test (w i) (hflux i)
        (hψ.of_le (by norm_num)) hψc Subset.rfl
    calc
      _ = ∑ i : Fin 2, ∫ x,
          flux a state.gradient i x * fderiv ℝ ψ x (w i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _
      _ = ∫ x, ∑ i : Fin 2,
          flux a state.gradient i x * fderiv ℝ ψ x (w i) := by
        rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm i)]
      _ = ∫ x, data.source x * ψ x := he.2.2
      _ = ∫ x, ψ x * data.source x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _
  have hlocal :=
    VariableEllipticDifferentiatedWeakEquation.equationOnLocallyL2
      hU w k a state.gradient state.hessian data.source
        (data.sourceDerivative k) ha hstate (data.source_weak k) horig
  have htransfer :=
    VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2_contDiff_one
      hU w a (fun j ↦ state.hessian j k) child.gradient
        (differentiatedSource w (w k) a state.gradient state.hessian
          (data.sourceDerivative k))
        (fun i j ↦ (ha i j).continuousOn)
        child.gradient_memLp hlocal.1 hchild hlocal.2
  intro φ hφ hφc hφU
  exact htransfer φ (hφ.of_le (by norm_num)) hφc hφU

/-- A candidate second source layer evaluated in a freshly extended finite
jet.  The old first layer may be represented by a different jet, so its
local agreement is an explicit premise of the weak-derivative theorem. -/
def secondDerivativeUsing
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (k q : Fin 2) : Plane → ℝ :=
  SmoothLinearExpr.eval (atomValue loadJet gradientJet)
    (SmoothLinearExpr.directionalDerivative (SourceAtom.next q) (w q)
      (SmoothLinearExpr.directionalDerivative (SourceAtom.next k) (w k)
        (equationSource w a data.directions)))

/-- Differentiate the retained first source layer with a newly extended
finite jet.  Only exact finite atom graphs and local agreement of that first
layer are required. -/
theorem sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (k q : Fin 2)
    (hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k)
        (equationSource w a data.directions)))
    (hfirst : Set.EqOn
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k)
          (equationSource w a data.directions)))
      (data.sourceDerivative k) U) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.sourceDerivative k)
      (data.secondDerivativeUsing loadJet gradientJet k q) (w q) U := by
  have hnew :=
    SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k)
        (equationSource w a data.directions)) hatoms
      (SmoothLinearExpr.coefficientsSmooth_directionalDerivative
        (coefficientsSmooth_equationSource w a has data.directions)
        (SourceAtom.next k) (w k))
  exact hnew.congr_on hfirst (fun _ _ ↦ rfl)

/-- Local-coefficient form of the retained first-source differentiation.
This is the version applicable to a boundary-chart coefficient on the
physical open core. -/
theorem sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms_on
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U) (hU : IsOpen U)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (k q : Fin 2)
    (hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k)
        (equationSource w a data.directions)))
    (hfirst : Set.EqOn
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k)
          (equationSource w a data.directions)))
      (data.sourceDerivative k) U) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.sourceDerivative k)
      (data.secondDerivativeUsing loadJet gradientJet k q) (w q) U := by
  have hnew :=
    SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
      hU (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k)
        (equationSource w a data.directions)) hatoms
      (SmoothLinearExpr.coefficientsContDiffOn_directionalDerivative hU
        (coefficientsContDiffOn_equationSource hU w a has data.directions)
        (SourceAtom.next k) (w k))
  exact hnew.congr_on hfirst (fun _ _ ↦ rfl)

/-- The finite newest-first jet of a retained equation source.  The zero slot
is the genuine source from the weak equation; positive slots are obtained by
formal differentiation in a candidate absolute atom jet. -/
def finiteSourceJetUsing
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ) :
    List (Fin 2) → Plane → ℝ
  | [] => data.source
  | directions@(_ :: _) =>
      SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.iteratedDirectionalDerivative SourceAtom.next w
          directions.reverse (equationSource w a data.directions))

/-- Exact finite weak graph of `finiteSourceJetUsing`.  The source expression
uses absolute atom slots through `data.directions.length + m`; only the first
positive slot must be identified with the retained source derivative. -/
theorem finiteSourceJetUsing_weak
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hload : ∀ q atomDirections,
      atomDirections.length ≤ data.directions.length + m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (q :: atomDirections)) (w q) U)
    (hgradient : ∀ q j atomDirections,
      atomDirections.length ≤ data.directions.length + m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (q :: atomDirections)) (w q) U)
    (hload_eq : ∀ atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (loadJet atomDirections) (data.loadJet atomDirections) U)
    (hgradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (gradientJet j atomDirections)
        (data.gradientJet j atomDirections) U) :
    ∀ q atomDirections, atomDirections.length ≤ m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (data.finiteSourceJetUsing loadJet gradientJet atomDirections)
        (data.finiteSourceJetUsing loadJet gradientJet
          (q :: atomDirections)) (w q) U := by
  intro q atomDirections hlength
  cases atomDirections with
  | nil =>
      have horder :=
        atomsSatisfy_iterated_equationSource_order w a data.directions [q]
      have heval : Set.EqOn
          (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
            (SmoothLinearExpr.directionalDerivative
              (SourceAtom.next q) (w q)
              (equationSource w a data.directions)))
          (SmoothLinearExpr.eval
            (atomValue data.loadJet data.gradientJet)
            (SmoothLinearExpr.directionalDerivative
              (SourceAtom.next q) (w q)
              (equationSource w a data.directions))) U := by
        apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
        simpa [SmoothLinearExpr.iteratedDirectionalDerivative] using
          horder.mono (by
            intro atom hatom
            cases atom with
            | load directions =>
                exact hload_eq directions (by
                  simpa [SourceAtom.order] using hatom)
            | gradient j directions =>
                exact hgradient_eq j directions (by
                  simpa [SourceAtom.order] using hatom))
      refine (data.source_weak q).congr_on (fun _ _ ↦ rfl) ?_
      intro x hx
      change data.sourceDerivative q x =
        SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next q) (w q)
            (equationSource w a data.directions)) x
      rw [heval hx]
      exact congrFun (data.sourceDerivative_eq q) x
  | cons k tail =>
      let currentDirections := k :: tail
      let expression := SmoothLinearExpr.iteratedDirectionalDerivative
        SourceAtom.next w currentDirections.reverse
          (equationSource w a data.directions)
      have horder : SmoothLinearExpr.AtomsSatisfy
          (fun atom ↦ atom.order ≤
            data.directions.length + currentDirections.length) expression := by
        simpa [expression, currentDirections] using
          (atomsSatisfy_iterated_equationSource_order
            w a data.directions currentDirections.reverse)
      have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
          (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
          expression := by
        apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
        exact horder.mono (by
          intro atom hatom
          have hbound : atom.order ≤ data.directions.length + m := by
            exact hatom.trans (Nat.add_le_add_left hlength _)
          cases atom with
          | load directions => exact hload q directions hbound
          | gradient j directions => exact hgradient q j directions hbound)
      have hstep :=
        SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms
          (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
          expression hatoms
          (SmoothLinearExpr.coefficientsSmooth_iteratedDirectionalDerivative
            (coefficientsSmooth_equationSource w a has data.directions)
            SourceAtom.next w currentDirections.reverse)
      simpa only [finiteSourceJetUsing, currentDirections, expression,
        List.reverse_cons,
        SmoothLinearExpr.iteratedDirectionalDerivative_append,
        SmoothLinearExpr.iteratedDirectionalDerivative] using hstep

/-- Local-coefficient form of `finiteSourceJetUsing_weak`.  It is the
arbitrary-depth source-jet theorem needed in a genuine boundary chart, where
the physical coefficient is smooth on the open core but no unrelated smooth
whole-plane extension is chosen. -/
theorem finiteSourceJetUsing_weak_on
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U) (hU : IsOpen U)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hload : ∀ q atomDirections,
      atomDirections.length ≤ data.directions.length + m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (q :: atomDirections)) (w q) U)
    (hgradient : ∀ q j atomDirections,
      atomDirections.length ≤ data.directions.length + m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (q :: atomDirections)) (w q) U)
    (hload_eq : ∀ atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (loadJet atomDirections) (data.loadJet atomDirections) U)
    (hgradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (gradientJet j atomDirections)
        (data.gradientJet j atomDirections) U) :
    ∀ q atomDirections, atomDirections.length ≤ m →
      HasWeakLineDerivAtOnLocallyL2 volume
        (data.finiteSourceJetUsing loadJet gradientJet atomDirections)
        (data.finiteSourceJetUsing loadJet gradientJet
          (q :: atomDirections)) (w q) U := by
  intro q atomDirections hlength
  cases atomDirections with
  | nil =>
      have horder :=
        atomsSatisfy_iterated_equationSource_order w a data.directions [q]
      have heval : Set.EqOn
          (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
            (SmoothLinearExpr.directionalDerivative
              (SourceAtom.next q) (w q)
              (equationSource w a data.directions)))
          (SmoothLinearExpr.eval
            (atomValue data.loadJet data.gradientJet)
            (SmoothLinearExpr.directionalDerivative
              (SourceAtom.next q) (w q)
              (equationSource w a data.directions))) U := by
        apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
        simpa [SmoothLinearExpr.iteratedDirectionalDerivative] using
          horder.mono (by
            intro atom hatom
            cases atom with
            | load directions =>
                exact hload_eq directions (by
                  simpa [SourceAtom.order] using hatom)
            | gradient j directions =>
                exact hgradient_eq j directions (by
                  simpa [SourceAtom.order] using hatom))
      refine (data.source_weak q).congr_on (fun _ _ ↦ rfl) ?_
      intro x hx
      change data.sourceDerivative q x =
        SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next q) (w q)
            (equationSource w a data.directions)) x
      rw [heval hx]
      exact congrFun (data.sourceDerivative_eq q) x
  | cons k tail =>
      let currentDirections := k :: tail
      let expression := SmoothLinearExpr.iteratedDirectionalDerivative
        SourceAtom.next w currentDirections.reverse
          (equationSource w a data.directions)
      have horder : SmoothLinearExpr.AtomsSatisfy
          (fun atom ↦ atom.order ≤
            data.directions.length + currentDirections.length) expression := by
        simpa [expression, currentDirections] using
          (atomsSatisfy_iterated_equationSource_order
            w a data.directions currentDirections.reverse)
      have hatoms : SmoothLinearExpr.AtomsHaveWeakDerivative volume U
          (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
          expression := by
        apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
        exact horder.mono (by
          intro atom hatom
          have hbound : atom.order ≤ data.directions.length + m := by
            exact hatom.trans (Nat.add_le_add_left hlength _)
          cases atom with
          | load directions => exact hload q directions hbound
          | gradient j directions => exact hgradient q j directions hbound)
      have hstep :=
        SmoothLinearExpr.hasWeakLineDerivAtOnLocallyL2_eval_directionalDerivative_of_atoms_on
          hU (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
          expression hatoms
          (SmoothLinearExpr.coefficientsContDiffOn_iteratedDirectionalDerivative
            hU (coefficientsContDiffOn_equationSource
              hU w a has data.directions)
            SourceAtom.next w currentDirections.reverse)
      simpa only [finiteSourceJetUsing, currentDirections, expression,
        List.reverse_cons,
        SmoothLinearExpr.iteratedDirectionalDerivative_append,
        SmoothLinearExpr.iteratedDirectionalDerivative] using hstep

/-- Relocalize a retained equation while preserving an arbitrary finite
source depth.  Absolute source atoms and the current state's gradient atoms
are deliberately supplied by separate finite jets: they generally have
different base states after a successor step. -/
def toLoadReadyOfFiniteJetData
    (m : ℕ) {sourceDepth : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state sourceGradientBase : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (sourceLoadData : FiniteLoadJetData sourceDepth w U)
    (sourceGradientData : FiniteGradientJetData
      sourceDepth w sourceGradientBase U)
    (hsourceDepth : data.directions.length + m ≤ sourceDepth)
    (childGradientData : FiniteGradientJetData m w state U)
    (hsourceLoad_eq : ∀ atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (sourceLoadData.jet atomDirections)
        (data.loadJet atomDirections) U)
    (hsourceGradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (sourceGradientData.jet j atomDirections)
        (data.gradientJet j atomDirections) U) :
    LoadReadyCycleData m w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  let sourceJet := data.finiteSourceJetUsing
    sourceLoadData.jet sourceGradientData.jet
  apply ParentCycleData.ofLocalizedEquationFiniteReady
    m w a state χ hχ hχc hχU hac has sourceJet childGradientData.jet
      childGradientData.gradient_eq childGradientData.hessian_eq
  · intro q atomDirections hlength
    exact data.finiteSourceJetUsing_weak has
      sourceLoadData.jet sourceGradientData.jet
      (fun q atomDirections hlength ↦
        sourceLoadData.weak q atomDirections (hlength.trans hsourceDepth))
      (fun q j atomDirections hlength ↦
        sourceGradientData.weak q j atomDirections
          (hlength.trans hsourceDepth))
      hsourceLoad_eq hsourceGradient_eq q atomDirections hlength
  · exact childGradientData.weak
  · change MemLp (data.source) 2 volume
    exact data.source_memLp
  · intro φ hφ hφc hφU
    simpa [sourceJet, finiteSourceJetUsing] using
      data.equation φ hφ hφc hφU

/-- Apply a compact coefficient cutoff and flatten a retained local equation
into the ordinary parent interface. -/
def toParent
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
  ParentCycleData.ofLocalizedEquationLocalDerivative
    w a state χ hχ hχc hχU hac has data.source data.sourceDerivative
      data.source_memLp data.source_weak data.equation

/-- Once the second source layer and the next local third columns are known,
upgrade the retained equation to a second-ready cycle without reconstructing
its provenance. -/
def toSecondReady
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (S : Fin 2 → Fin 2 → Plane → ℝ)
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U)
    (hS : ∀ k q, HasWeakLineDerivAtOnLocallyL2 volume
      (data.sourceDerivative k) (S k q) (w q) U) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
  ParentCycleData.ofLocalizedEquationLocalSecondDerivative
    w a state χ hχ hχc hχU hac has data.source data.sourceDerivative S
      columns data.source_memLp data.source_weak hS data.equation

/-- Upgrade through a freshly extended finite jet.  This is the constructive
provenance path used by the forward bootstrap: the second source layer is
defined by the retained expression rather than supplied as an unrelated
function. -/
def toSecondReadyUsing
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U)
    (hatoms : ∀ k q, SmoothLinearExpr.AtomsHaveWeakDerivative volume U
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k)
        (equationSource w a data.directions)))
    (hfirst : ∀ k, Set.EqOn
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k)
          (equationSource w a data.directions)))
      (data.sourceDerivative k) U) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
  data.toSecondReady χ hχ hχc hχU hac has
    (fun k q ↦ data.secondDerivativeUsing loadJet gradientJet k q)
    columns (fun k q ↦
      data.sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms
        has loadJet gradientJet k q (hatoms k q) (hfirst k))

/-- Finite-order interface for the next source layer.  Weak graphs and local
agreement are required only through the exact order occurring after one
more formal derivative of the retained source expression. -/
def toSecondReadyOfFiniteJet
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U)
    (hload : ∀ q atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (q :: atomDirections)) (w q) U)
    (hgradient : ∀ q j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (q :: atomDirections)) (w q) U)
    (hload_eq : ∀ atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (loadJet atomDirections) (data.loadJet atomDirections) U)
    (hgradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (gradientJet j atomDirections)
        (data.gradientJet j atomDirections) U) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state := by
  have horder (k : Fin 2) : SmoothLinearExpr.AtomsSatisfy
      (fun atom ↦ match atom with
        | .load atomDirections =>
            atomDirections.length ≤ data.directions.length + 1
        | .gradient _ atomDirections =>
            atomDirections.length ≤ data.directions.length + 1)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k)
        (equationSource w a data.directions)) := by
    refine SmoothLinearExpr.AtomsSatisfy.directionalDerivative
      (atomsSatisfy_equationSource_order w a data.directions)
      (SourceAtom.next k) (w k) ?_ ?_
    · intro atom hatom
      cases atom with
      | load atomDirections => exact hatom.trans (Nat.le_succ _)
      | gradient j atomDirections => exact hatom.trans (Nat.le_succ _)
    · intro atom hatom
      cases atom with
      | load atomDirections =>
          simpa [SourceAtom.next] using Nat.succ_le_succ hatom
      | gradient j atomDirections =>
          simpa [SourceAtom.next] using Nat.succ_le_succ hatom
  have hatoms (k q : Fin 2) :
      SmoothLinearExpr.AtomsHaveWeakDerivative volume U
        (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k)
          (equationSource w a data.directions)) := by
    apply SmoothLinearExpr.atomsHaveWeakDerivative_of_atomsSatisfy
    exact (horder k).mono (by
      intro atom hatom
      cases atom with
      | load atomDirections => exact hload q atomDirections hatom
      | gradient j atomDirections => exact hgradient q j atomDirections hatom)
  have hfirst (k : Fin 2) : Set.EqOn
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k)
          (equationSource w a data.directions)))
      (data.sourceDerivative k) U := by
    have heval : Set.EqOn
        (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next k) (w k)
            (equationSource w a data.directions)))
        (SmoothLinearExpr.eval (atomValue data.loadJet data.gradientJet)
          (SmoothLinearExpr.directionalDerivative
            (SourceAtom.next k) (w k)
            (equationSource w a data.directions))) U := by
      apply SmoothLinearExpr.eval_eqOn_of_atomsSatisfy
      exact (horder k).mono (by
        intro atom hatom
        cases atom with
        | load atomDirections => exact hload_eq atomDirections hatom
        | gradient j atomDirections => exact hgradient_eq j atomDirections hatom)
    intro x hx
    rw [heval hx]
    exact (congrFun (data.sourceDerivative_eq k) x).symm
  exact data.toSecondReadyUsing χ hχ hχc hχU hac has
    loadJet gradientJet columns hatoms hfirst

/-- Upgrade from reusable finite load and source-gradient packages, together
with the local third columns of the current equation state.  The gradient
package may be rooted at an earlier state whose absolute jet indexes the
source expression. -/
def toSecondReadyOfFiniteJetData
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    {gradientBaseState : GlobalWeakH2State volume w}
    (data : LocalEquationFirstJet w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadData : FiniteLoadJetData (data.directions.length + 1) w U)
    (gradientData : FiniteGradientJetData m w gradientBaseState U)
    (hm : data.directions.length + 1 ≤ m)
    (columns : ∀ k,
      GlobalWeakH2State.LocalThirdColumn volume w state k U)
    (hload_eq : ∀ atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (loadData.jet atomDirections)
        (data.loadJet atomDirections) U)
    (hgradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.directions.length + 1 →
      Set.EqOn (gradientData.jet j atomDirections)
        (data.gradientJet j atomDirections) U) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
  data.toSecondReadyOfFiniteJet χ hχ hχc hχU hac has
    loadData.jet gradientData.jet columns
    loadData.weak
    (fun q j atomDirections hlength ↦
      gradientData.weak q j atomDirections (hlength.trans hm))
    hload_eq hgradient_eq

/-- A retained local equation already coupled to the finite load package
needed for its next source derivative. -/
structure WithLoadData
    (w : Fin 2 → Plane) (a : Fin 2 → Fin 2 → Plane → ℝ)
    (state : GlobalWeakH2State volume w) (U : Set Plane) where
  seed : LocalEquationFirstJet w a state U
  loadData : FiniteLoadJetData (seed.directions.length + 1) w U
  load_eq : ∀ atomDirections,
    atomDirections.length ≤ seed.directions.length + 1 →
    Set.EqOn (loadData.jet atomDirections)
      (seed.loadJet atomDirections) U

namespace WithLoadData

/-- Restrict a load-ready retained equation to a smaller domain without
changing any of its representatives or finite depths. -/
def restrict
    {U V : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : WithLoadData w a state U) (hVU : V ⊆ U) :
    WithLoadData w a state V where
  seed := data.seed.restrict hVU
  loadData :=
    { jet := data.loadData.jet
      weak := fun q atomDirections hlength ↦
        (data.loadData.weak q atomDirections hlength).restrict hVU }
  load_eq := fun atomDirections hlength ↦
    (data.load_eq atomDirections hlength).mono hVU

/-- The two correctly based gradient packages needed to upgrade one retained
equation: an absolute source-expression tower and a child-local depth-one
package supplying the new equation's third columns. -/
structure GradientPackages
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : WithLoadData w a state U) where
  sourceDepth : ℕ
  sourceBaseState : GlobalWeakH2State volume w
  sourceData : FiniteGradientJetData sourceDepth w sourceBaseState U
  sourceDepth_ge : data.seed.directions.length + 1 ≤ sourceDepth
  childData : FiniteGradientJetData 1 w state U
  source_eq : ∀ j atomDirections,
    atomDirections.length ≤ data.seed.directions.length + 1 →
    Set.EqOn (sourceData.jet j atomDirections)
      (data.seed.gradientJet j atomDirections) U

/-- Once the absolute source-gradient package and the current child's local
gradient package are available, a load-ready retained equation becomes a
second-ready cycle without further source data. -/
def toSecondReady
    {m : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    {gradientBaseState : GlobalWeakH2State volume w}
    (data : WithLoadData w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (sourceGradientData : FiniteGradientJetData m w gradientBaseState U)
    (hm : data.seed.directions.length + 1 ≤ m)
    (childGradientData : FiniteGradientJetData 1 w state U)
    (hgradient_eq : ∀ j atomDirections,
      atomDirections.length ≤ data.seed.directions.length + 1 →
      Set.EqOn (sourceGradientData.jet j atomDirections)
        (data.seed.gradientJet j atomDirections) U) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
  data.seed.toSecondReadyOfFiniteJetData χ hχ hχc hχU hac has
    data.loadData sourceGradientData hm
      (childGradientData.localThirdColumns (by omega))
      data.load_eq hgradient_eq

/-- Consume a packaged, base-correct gradient upgrade. -/
def toSecondReadyOfGradientPackages
    {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {state : GlobalWeakH2State volume w}
    (data : WithLoadData w a state U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (gradient : GradientPackages data) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) state :=
  data.toSecondReady χ hχ hχc hχU hac has gradient.sourceData
    gradient.sourceDepth_ge gradient.childData gradient.source_eq

/-- Pointwise package upgrade for an arbitrary finite family, keeping the
absolute source jets separate from the child-local column packages. -/
def familyToSecondReady
    {ι : Type*} {U : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (state : ι → GlobalWeakH2State volume w)
    (gradientBaseState : ι → GlobalWeakH2State volume w)
    (m : ι → ℕ)
    (data : ∀ i, WithLoadData w a (state i) U)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (sourceGradientData : ∀ i, FiniteGradientJetData
      (m i) w (gradientBaseState i) U)
    (hm : ∀ i, (data i).seed.directions.length + 1 ≤ m i)
    (childGradientData : ∀ i, FiniteGradientJetData 1 w (state i) U)
    (hgradient_eq : ∀ i j atomDirections,
      atomDirections.length ≤ (data i).seed.directions.length + 1 →
      Set.EqOn ((sourceGradientData i).jet j atomDirections)
        ((data i).seed.gradientJet j atomDirections) U) :
    ∀ i, SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a) (state i) :=
  fun i ↦ (data i).toSecondReady χ hχ hχc hχU hac has
    (sourceGradientData i) (hm i) (childGradientData i) (hgradient_eq i)

end WithLoadData

end LocalEquationFirstJet

/-- Common geometric and coefficient hypotheses for all parents in one
finite level.  They are exactly the shared hypotheses of the arbitrary-order
difference-quotient estimate. -/
structure PatchData (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ) where
  η : Plane → ℝ
  K : Set Plane
  V : Set Plane
  η_smooth : ContDiff ℝ ∞ η
  K_compact : IsCompact K
  η_support : tsupport η ⊆ K
  V_measurable : MeasurableSet V
  V_subset : V ⊆ K
  η_one : ∀ x ∈ V, η x = 1
  a_compact : ∀ i j, HasCompactSupport (a i j)
  a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j)
  κ : ℝ
  C : ℝ
  B : ℝ
  D : ℝ
  δa : ℝ
  κ_pos : 0 < κ
  C_nonneg : 0 ≤ C
  D_nonneg : 0 ≤ D
  δa_pos : 0 < δa
  η_sq_le_one : ∀ x ∈ K, η x ^ 2 ≤ 1
  coefficients_continuous : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
    ContinuousOn (fun x ↦ a i j (x + h • w q)) K
  quotients_continuous : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
    ContinuousOn (quotient (a i j) (w q) h) K
  elliptic : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
    ∀ ξ : Fin 2 → ℝ,
    κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        ξ i * a i j (x + h • w q) * ξ j
  coefficients_sq_le : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
    (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x + h • w q)) ^ 2) ≤ C
  quotients_sq_le : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
    (∑ i : Fin 2, ∑ j : Fin 2,
      (quotient (a i j) (w q) h x) ^ 2) ≤ B
  cutoff_deriv_sq_le : ∀ x ∈ K,
    (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D
  δg : ℝ
  δg_pos : 0 < δg
  innerShift : ∀ (q : Fin 2) (h : ℝ), 0 < h → ‖h • w q‖ < δg →
    ∀ x ∈ V, x + h • w q ∈ K

namespace PatchData

/-- A continuous coefficient has continuous translated finite differences
for every fixed step, including the literal zero-step definition. -/
theorem quotient_continuous
    (f : Plane → ℝ) (hf : Continuous f) (v : Plane) (h : ℝ) :
    Continuous (quotient f v h) := by
  exact ((hf.comp (continuous_id.add continuous_const)).sub hf).div_const h

/-- Smooth compactly supported matrix coefficients have one uniform
difference-quotient square bound in all two coordinate directions. -/
theorem exists_quotients_sq_bound
    (w : Fin 2 → Plane) (a : Fin 2 → Fin 2 → Plane → ℝ)
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    (a_compact : ∀ i j, HasCompactSupport (a i j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : Fin 2) (h : ℝ) (x : Plane),
      (∑ i : Fin 2, ∑ j : Fin 2,
        (quotient (a i j) (w q) h x) ^ 2) ≤ B := by
  choose L hL using fun i j ↦ PlaneSmoothDifferenceLimit.lipschitz
    (a i j) ((a_smooth i j).of_le (by norm_num)) (a_compact i j)
  let bound : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun q i j ↦ ((L i j : ℝ) * ‖w q‖) ^ 2
  let B : ℝ := ∑ q : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, bound q i j
  refine ⟨B, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · intro q h x
    calc
      (∑ i : Fin 2, ∑ j : Fin 2,
          (quotient (a i j) (w q) h x) ^ 2) ≤
          ∑ i : Fin 2, ∑ j : Fin 2, bound q i j := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hbound := PlaneSmoothDifferenceLimit.quotient_bound
          (hL i j) x (w q) h
        have hnon : 0 ≤ (L i j : ℝ) * ‖w q‖ := mul_nonneg
          (NNReal.coe_nonneg _) (norm_nonneg _)
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hnon).2 (by
          simpa [Real.norm_eq_abs] using hbound)
      _ ≤ B := by
        dsimp only [B]
        exact Finset.single_le_sum
          (s := Finset.univ)
          (f := fun q' : Fin 2 ↦ ∑ i : Fin 2, ∑ j : Fin 2, bound q' i j)
          (fun q' _ ↦ Finset.sum_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ by
              dsimp only [bound]
              exact sq_nonneg _)
          (Finset.mem_univ q)

/-- Smooth compactly supported matrix coefficients have one global
sum-of-squares bound, hence also a bound after every translation. -/
theorem exists_coefficients_sq_bound
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    (a_compact : ∀ i j, HasCompactSupport (a i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane,
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j x) ^ 2) ≤ C := by
  choose A hA using fun i j ↦
    (a_compact i j).exists_bound_of_continuous (a_smooth i j).continuous
  let C : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · intro x
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hAnonneg : 0 ≤ A i j :=
      (norm_nonneg (a i j 0)).trans (hA i j 0)
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hAnonneg).2 (by
      simpa [Real.norm_eq_abs] using hA i j x)

/-- The directional first derivatives of a smooth compact cutoff have one
global finite sum-of-squares bound in the chosen frame. -/
theorem exists_cutoff_deriv_sq_bound
    (w : Fin 2 → Plane) (η : Plane → ℝ)
    (η_smooth : ContDiff ℝ ∞ η) (η_compact : HasCompactSupport η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Plane,
      (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D := by
  have hsmooth : ∀ i : Fin 2,
      ContDiff ℝ 0 (fun x ↦ fderiv ℝ η x (w i)) := by
    intro i
    exact (η_smooth.fderiv_right (m := 0) (by norm_num)).clm_apply
      contDiff_const
  have hcompact : ∀ i : Fin 2,
      HasCompactSupport (fun x ↦ fderiv ℝ η x (w i)) := by
    intro i
    exact η_compact.fderiv_apply (𝕜 := ℝ) (w i)
  choose A hA using fun i ↦
    (hcompact i).exists_bound_of_continuous (hsmooth i).continuous
  let D : ℝ := ∑ i : Fin 2, (A i) ^ 2
  refine ⟨D, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  intro x
  apply Finset.sum_le_sum
  intro i _
  have hAnonneg : 0 ≤ A i :=
    (norm_nonneg (fderiv ℝ η 0 (w i))).trans (hA i 0)
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) hAnonneg).2 (by
    simpa [Real.norm_eq_abs] using hA i x)

/-- Compact-buffer geometry needed by one elliptic patch.  Both shift radii
are constructed relative to the same explicit open plateau. -/
structure BufferGeometry
    (w : Fin 2 → Plane) (V O : Set Plane) where
  η : Plane → ℝ
  K : Set Plane
  η_smooth : ContDiff ℝ ∞ η
  η_compact : HasCompactSupport η
  K_compact : IsCompact K
  η_support : tsupport η ⊆ K
  V_subset : V ⊆ K
  η_one : ∀ x ∈ V, η x = 1
  η_sq_le_one : ∀ x ∈ K, η x ^ 2 ≤ 1
  δa : ℝ
  δa_pos : 0 < δa
  shifted_outer_mem : ∀ (q : Fin 2) (h : ℝ),
    ‖h • w q‖ < δa → ∀ x ∈ K, x + h • w q ∈ O
  δg : ℝ
  δg_pos : 0 < δg
  shifted_inner_mem : ∀ (q : Fin 2) (h : ℝ),
    0 < h → ‖h • w q‖ < δg → ∀ x ∈ V,
      x + h • w q ∈ K

/-- Every compact subset of an open planar set has the full two-radius
buffer geometry required by `PatchData`. -/
theorem bufferGeometry_nonempty
    (w : Fin 2 → Plane) {V O : Set Plane}
    (hV : IsCompact V) (hO : IsOpen O) (hVO : V ⊆ O) :
    Nonempty (BufferGeometry w V O) := by
  obtain ⟨δg, hδg, hBO⟩ := hV.exists_cthickening_subset_open hO hVO
  let B : Set Plane := Metric.cthickening δg V
  have hB : IsCompact B := hV.cthickening
  obtain ⟨η, hη, hηc, hηO, hηone, hηrange⟩ :=
    ConformalMetricPatching.exists_contDiff_cutoff_one_on_compact_subset_open_Icc
      hB hO hBO
  let K : Set Plane := B ∪ tsupport η
  have hK : IsCompact K := hB.union hηc
  have hKO : K ⊆ O := union_subset hBO hηO
  obtain ⟨δa, hδa, hshiftO⟩ :=
    hK.exists_cthickening_subset_open hO hKO
  refine ⟨
    { η := η
      K := K
      η_smooth := hη
      η_compact := hηc
      K_compact := hK
      η_support := subset_union_right
      V_subset := (Metric.self_subset_cthickening V).trans subset_union_left
      η_one := ?_
      η_sq_le_one := ?_
      δa := δa
      δa_pos := hδa
      shifted_outer_mem := ?_
      δg := δg
      δg_pos := hδg
      shifted_inner_mem := ?_ }⟩
  · intro x hx
    exact hηone.self_of_nhdsSet x
      (Metric.self_subset_cthickening V hx)
  · intro x _hx
    have hrange := hηrange x
    nlinarith [mul_nonneg hrange.1 (sub_nonneg.mpr hrange.2)]
  · intro q h hh x hx
    apply hshiftO
    apply Metric.thickening_subset_cthickening δa K
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x, hx, by
      simpa only [dist_eq_norm, add_sub_cancel_left] using hh⟩
  · intro q h _hpos hh x hx
    apply subset_union_left
    apply Metric.thickening_subset_cthickening δg V
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x, hx, by
      simpa only [dist_eq_norm, add_sub_cancel_left] using hh⟩

/-- Build `PatchData` from its genuine geometric and quantitative estimates.
The two continuity families are derived from smoothness and therefore cannot
be supplied as independent target-shaped hypotheses. -/
def ofSmoothEstimates
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    (η : Plane → ℝ) (K V : Set Plane)
    (η_smooth : ContDiff ℝ ∞ η)
    (K_compact : IsCompact K) (η_support : tsupport η ⊆ K)
    (V_measurable : MeasurableSet V) (V_subset : V ⊆ K)
    (η_one : ∀ x ∈ V, η x = 1)
    (a_compact : ∀ i j, HasCompactSupport (a i j))
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    (κ C B D δa : ℝ) (κ_pos : 0 < κ)
    (C_nonneg : 0 ≤ C) (D_nonneg : 0 ≤ D) (δa_pos : 0 < δa)
    (η_sq_le_one : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (elliptic : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * a i j (x + h • w q) * ξ j)
    (coefficients_sq_le : ∀ (q : Fin 2) (h : ℝ),
      ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2,
        (a i j (x + h • w q)) ^ 2) ≤ C)
    (quotients_sq_le : ∀ (q : Fin 2) (h : ℝ),
      ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2,
        (quotient (a i j) (w q) h x) ^ 2) ≤ B)
    (cutoff_deriv_sq_le : ∀ x ∈ K,
      (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D)
    (δg : ℝ) (δg_pos : 0 < δg)
    (innerShift : ∀ (q : Fin 2) (h : ℝ),
      0 < h → ‖h • w q‖ < δg → ∀ x ∈ V,
        x + h • w q ∈ K) :
    PatchData w a where
  η := η
  K := K
  V := V
  η_smooth := η_smooth
  K_compact := K_compact
  η_support := η_support
  V_measurable := V_measurable
  V_subset := V_subset
  η_one := η_one
  a_compact := a_compact
  a_smooth := a_smooth
  κ := κ
  C := C
  B := B
  D := D
  δa := δa
  κ_pos := κ_pos
  C_nonneg := C_nonneg
  D_nonneg := D_nonneg
  δa_pos := δa_pos
  η_sq_le_one := η_sq_le_one
  coefficients_continuous := by
    intro q h _ i j
    exact ((a_smooth i j).continuous.comp
      (continuous_id.add continuous_const)).continuousOn
  quotients_continuous := by
    intro q h _ i j
    exact (quotient_continuous (a i j) (a_smooth i j).continuous
      (w q) h).continuousOn
  elliptic := elliptic
  coefficients_sq_le := coefficients_sq_le
  quotients_sq_le := quotients_sq_le
  cutoff_deriv_sq_le := cutoff_deriv_sq_le
  δg := δg
  δg_pos := δg_pos
  innerShift := innerShift

/-- Smooth compact data automatically supply every upper bound and
continuity field of `PatchData`.  Only the genuine buffer geometry and the
ellipticity lower bound remain as mathematical inputs. -/
theorem nonempty_ofSmoothEllipticBuffer
    {w : Fin 2 → Plane} {a : Fin 2 → Fin 2 → Plane → ℝ}
    (η : Plane → ℝ) (K V : Set Plane)
    (η_smooth : ContDiff ℝ ∞ η) (η_compact : HasCompactSupport η)
    (K_compact : IsCompact K) (η_support : tsupport η ⊆ K)
    (V_measurable : MeasurableSet V) (V_subset : V ⊆ K)
    (η_one : ∀ x ∈ V, η x = 1)
    (a_compact : ∀ i j, HasCompactSupport (a i j))
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    (κ δa : ℝ) (κ_pos : 0 < κ) (δa_pos : 0 < δa)
    (η_sq_le_one : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (elliptic : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * a i j (x + h • w q) * ξ j)
    (δg : ℝ) (δg_pos : 0 < δg)
    (innerShift : ∀ (q : Fin 2) (h : ℝ),
      0 < h → ‖h • w q‖ < δg → ∀ x ∈ V,
        x + h • w q ∈ K) :
    ∃ patch : PatchData w a, patch.V = V := by
  obtain ⟨C, hC, hcoeff⟩ :=
    exists_coefficients_sq_bound a a_smooth a_compact
  obtain ⟨B, _hB, hquot⟩ :=
    exists_quotients_sq_bound w a a_smooth a_compact
  obtain ⟨D, hD, hcutoff⟩ :=
    exists_cutoff_deriv_sq_bound w η η_smooth η_compact
  exact ⟨ofSmoothEstimates η K V η_smooth K_compact η_support
    V_measurable V_subset η_one a_compact a_smooth
    κ C B D δa κ_pos hC hD δa_pos η_sq_le_one elliptic
    (fun _q _h _hh x _hx ↦ hcoeff (x + _h • w _q))
    (fun q h _hh x _hx ↦ hquot q h x)
    (fun x _hx ↦ hcutoff x) δg δg_pos innerShift, rfl⟩

/-- A compact localization of a smooth elliptic matrix automatically has
`PatchData` on every smaller buffer whose allowed shifts remain inside the
plateau of the localization cutoff. -/
theorem nonempty_localized_ofSmoothEllipticBuffer
    {w : Fin 2 → Plane} (a : Fin 2 → Fin 2 → Plane → ℝ)
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    (χ : Plane → ℝ) (χ_smooth : ContDiff ℝ ∞ χ)
    (χ_compact : HasCompactSupport χ)
    (η : Plane → ℝ) (K V W : Set Plane)
    (η_smooth : ContDiff ℝ ∞ η) (η_compact : HasCompactSupport η)
    (K_compact : IsCompact K) (η_support : tsupport η ⊆ K)
    (V_measurable : MeasurableSet V) (V_subset : V ⊆ K)
    (η_one : ∀ x ∈ V, η x = 1)
    (κ δa : ℝ) (κ_pos : 0 < κ) (δa_pos : 0 < δa)
    (η_sq_le_one : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (shift_mem : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa →
      ∀ x ∈ K, x + h • w q ∈ W)
    (χ_one : ∀ y ∈ W, χ y = 1)
    (elliptic_on : ∀ y ∈ W, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * a i j y * ξ j)
    (δg : ℝ) (δg_pos : 0 < δg)
    (innerShift : ∀ (q : Fin 2) (h : ℝ),
      0 < h → ‖h • w q‖ < δg → ∀ x ∈ V,
        x + h • w q ∈ K) :
    ∃ patch : PatchData w
        (VariableEllipticCutoffSource.coefficient χ a),
      patch.V = V := by
  refine nonempty_ofSmoothEllipticBuffer η K V η_smooth η_compact
    K_compact η_support V_measurable V_subset η_one
    (VariableEllipticCutoffSource.coefficient_hasCompactSupport a χ_compact)
    (VariableEllipticCutoffSource.coefficient_contDiff a χ_smooth a_smooth)
    κ δa κ_pos δa_pos η_sq_le_one ?_ δg δg_pos innerShift
  intro q h hh x hx ξ
  have hy : x + h • w q ∈ W := shift_mem q h hh x hx
  simpa [VariableEllipticCutoffSource.coefficient, χ_one _ hy] using
    elliptic_on (x + h • w q) hy ξ

/-- Smooth compactly supported uniformly elliptic coefficients admit full
`PatchData` on every compact inner region contained in an open elliptic
plateau. -/
theorem nonempty_ofCompactPlateau
    {w : Fin 2 → Plane} (a : Fin 2 → Fin 2 → Plane → ℝ)
    (a_compact : ∀ i j, HasCompactSupport (a i j))
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    {V O : Set Plane} (V_compact : IsCompact V)
    (O_open : IsOpen O) (V_subset_O : V ⊆ O)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ O, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * a i j y * ξ j) :
    ∃ patch : PatchData w a, patch.V = V := by
  obtain ⟨geometry⟩ := bufferGeometry_nonempty w V_compact O_open V_subset_O
  exact nonempty_ofSmoothEllipticBuffer
    geometry.η geometry.K V
    geometry.η_smooth geometry.η_compact geometry.K_compact
    geometry.η_support V_compact.measurableSet geometry.V_subset
    geometry.η_one a_compact a_smooth
    κ geometry.δa κ_pos geometry.δa_pos geometry.η_sq_le_one
    (fun q h hh x hx ↦ elliptic_on (x + h • w q)
      (geometry.shifted_outer_mem q h hh x hx))
    geometry.δg geometry.δg_pos geometry.shifted_inner_mem

/-- Fully construct the patch for a localized coefficient from a compact
inner set contained in an open elliptic plateau. -/
theorem nonempty_localized_ofCompactPlateau
    {w : Fin 2 → Plane} (a : Fin 2 → Fin 2 → Plane → ℝ)
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    (χ : Plane → ℝ) (χ_smooth : ContDiff ℝ ∞ χ)
    (χ_compact : HasCompactSupport χ)
    {V O : Set Plane} (V_compact : IsCompact V)
    (O_open : IsOpen O) (V_subset_O : V ⊆ O)
    (χ_one : ∀ y ∈ O, χ y = 1)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ O, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * a i j y * ξ j) :
    ∃ patch : PatchData w
        (VariableEllipticCutoffSource.coefficient χ a),
      patch.V = V := by
  obtain ⟨geometry⟩ := bufferGeometry_nonempty w V_compact O_open V_subset_O
  exact nonempty_localized_ofSmoothEllipticBuffer
    a a_smooth χ χ_smooth χ_compact
    geometry.η geometry.K V O
    geometry.η_smooth geometry.η_compact geometry.K_compact
    geometry.η_support V_compact.measurableSet geometry.V_subset
    geometry.η_one κ geometry.δa κ_pos geometry.δa_pos
    geometry.η_sq_le_one geometry.shifted_outer_mem χ_one elliptic_on
    geometry.δg geometry.δg_pos geometry.shifted_inner_mem

end PatchData

/-- All finite patch and cutoff choices needed to construct a head-first
look-ahead chain.  At length zero it records the first source localization.
Each successor cell first extends the chain using the current final
coefficient and then appends the source cutoff needed by the next cell. -/
inductive ForwardLookaheadBuildSchedule
    (w : Fin 2 → Plane) (Ueq : Set Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ) :
    {s : ℕ} → ForwardCoefficientCutoffSchedule w Ueq a s → Type
  | zero (χ : Plane → ℝ) (smooth : ContDiff ℝ ∞ χ)
      (compact : HasCompactSupport χ) (support : tsupport χ ⊆ Ueq) :
      ForwardLookaheadBuildSchedule w Ueq a
        (ForwardCoefficientCutoffSchedule.last a χ smooth compact support)
  | succ {s : ℕ}
      {schedule : ForwardCoefficientCutoffSchedule w Ueq a s}
      (previous : ForwardLookaheadBuildSchedule w Ueq a schedule)
      (patch : PatchData w schedule.finalCoefficient)
      (ψ : Plane → ℝ) (smooth : ContDiff ℝ ∞ ψ)
      (compact : HasCompactSupport ψ) (support : tsupport ψ ⊆ patch.V)
      (plateau : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
      (χ : Plane → ℝ) (sourceSmooth : ContDiff ℝ ∞ χ)
      (sourceCompact : HasCompactSupport χ)
      (sourceSupport : tsupport χ ⊆ Ueq) :
      ForwardLookaheadBuildSchedule w Ueq a
        (schedule.snoc χ sourceSmooth sourceCompact sourceSupport)

/-- One constructible shrinking-domain cell for the corrected look-ahead
induction. -/
structure ShrinkingLookaheadCell
    (s : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ) (core Ueq : Set Plane) where
  nextDomain : Set Plane
  next_open : IsOpen nextDomain
  core_subset : core ⊆ nextDomain
  next_subset : nextDomain ⊆ Ueq
  schedule : ForwardCoefficientCutoffSchedule w Ueq a s
  patch : PatchData w schedule.finalCoefficient
  analyticCutoff : Plane → ℝ
  analytic_smooth : ContDiff ℝ ∞ analyticCutoff
  analytic_compact : HasCompactSupport analyticCutoff
  analytic_support : tsupport analyticCutoff ⊆ patch.V
  analytic_plateau : ∀ x ∈ nextDomain,
    analyticCutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)
  readinessCutoff : Plane → ℝ
  readiness_smooth : ContDiff ℝ ∞ readinessCutoff
  readiness_compact : HasCompactSupport readinessCutoff
  readiness_support : tsupport readinessCutoff ⊆ nextDomain
  readiness_one : ∀ x ∈ core,
    readinessCutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)

/-- A shrinking cell exists around every compact core inside the current
open equation domain. -/
theorem ShrinkingLookaheadCell.nonempty
    (s : ℕ) (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (a_smooth : ∀ i j, ContDiff ℝ ∞ (a i j))
    {core Ueq : Set Plane} (core_compact : IsCompact core)
    (Ueq_open : IsOpen Ueq) (core_subset : core ⊆ Ueq)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ Ueq, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    Nonempty (ShrinkingLookaheadCell s w a core Ueq) := by
  obtain ⟨K₁, hK₁, hK₁closed, hcoreK₁, hK₁U⟩ :=
    exists_compact_closed_between core_compact Ueq_open core_subset
  obtain ⟨K₂, hK₂, hK₂closed, hK₁K₂, hK₂U⟩ :=
    exists_compact_closed_between hK₁ Ueq_open hK₁U
  obtain ⟨K₃, hK₃, hK₃closed, hK₂K₃, hK₃U⟩ :=
    exists_compact_closed_between hK₂ Ueq_open hK₂U
  obtain ⟨ψ, hψ, hψc, hψsupp, hψone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      hK₁ isOpen_interior hK₁K₂
  obtain ⟨χ, hχ, hχc, hχsupp, hχone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      hK₃ Ueq_open hK₃U
  obtain ⟨ζ, hζ, hζc, hζsupp, hζone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      core_compact isOpen_interior hcoreK₁
  let schedule := ForwardCoefficientCutoffSchedule.repeated
    w Ueq a χ hχ hχc hχsupp s
  have hψK₃ : tsupport ψ ⊆ interior K₃ :=
    hψsupp.trans (interior_subset.trans hK₂K₃)
  obtain ⟨geometry⟩ := PatchData.bufferGeometry_nonempty
    w hψc isOpen_interior hψK₃
  have hfinalSmooth : ∀ i j,
      ContDiff ℝ ∞ (schedule.finalCoefficient i j) :=
    schedule.finalCoefficient_contDiff a_smooth
  have hfinalCompact : ∀ i j,
      HasCompactSupport (schedule.finalCoefficient i j) :=
    schedule.finalCoefficient_hasCompactSupport
  have hfinalEq : ∀ i j {y : Plane}, y ∈ interior K₃ →
      schedule.finalCoefficient i j y = a i j y := by
    intro i j y hy
    exact ForwardCoefficientCutoffSchedule.repeat_finalCoefficient_apply_of_eq_one
      w Ueq K₃ a χ hχ hχc hχsupp
        (fun x hx ↦ hχone.self_of_nhdsSet x hx) s i j
        (interior_subset hy)
  have hfinalElliptic : ∀ (q : Fin 2) (h : ℝ),
      ‖h • w q‖ < geometry.δa → ∀ x ∈ geometry.K,
      ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * schedule.finalCoefficient i j (x + h • w q) * ξ j := by
    intro q h hh x hx ξ
    have hy : x + h • w q ∈ interior K₃ :=
      geometry.shifted_outer_mem q h hh x hx
    simpa only [hfinalEq _ _ hy] using
      elliptic_on (x + h • w q) (hK₃U (interior_subset hy)) ξ
  obtain ⟨C, hC, hcoeff⟩ := PatchData.exists_coefficients_sq_bound
    schedule.finalCoefficient hfinalSmooth hfinalCompact
  obtain ⟨B, _hB, hquot⟩ := PatchData.exists_quotients_sq_bound
    w schedule.finalCoefficient hfinalSmooth hfinalCompact
  obtain ⟨D, hD, hcutoff⟩ := PatchData.exists_cutoff_deriv_sq_bound
    w geometry.η geometry.η_smooth geometry.η_compact
  let patch : PatchData w schedule.finalCoefficient :=
    PatchData.ofSmoothEstimates geometry.η geometry.K (tsupport ψ)
      geometry.η_smooth geometry.K_compact geometry.η_support
      hψc.measurableSet geometry.V_subset geometry.η_one
      hfinalCompact hfinalSmooth κ C B D geometry.δa κ_pos hC hD
      geometry.δa_pos geometry.η_sq_le_one hfinalElliptic
      (fun q h _hh x _hx ↦ hcoeff (x + h • w q))
      (fun q h _hh x _hx ↦ hquot q h x)
      (fun x _hx ↦ hcutoff x) geometry.δg geometry.δg_pos
      geometry.shifted_inner_mem
  exact ⟨
    { nextDomain := interior K₁
      next_open := isOpen_interior
      core_subset := hcoreK₁
      next_subset := interior_subset.trans hK₁U
      schedule := schedule
      patch := patch
      analyticCutoff := ψ
      analytic_smooth := hψ
      analytic_compact := hψc
      analytic_support := Set.Subset.rfl
      analytic_plateau := fun x hx ↦
        eventually_nhdsSet_iff_forall.mp hψone x (interior_subset hx)
      readinessCutoff := ζ
      readiness_smooth := hζ
      readiness_compact := hζc
      readiness_support := hζsupp
      readiness_one := fun x hx ↦
        eventually_nhdsSet_iff_forall.mp hζone x hx }⟩

/-- Recursion state with an explicitly shrinking open equation domain that
continues to contain the fixed compact core. -/
structure ShrinkingReadyLookahead
    (m : ℕ) (w : Fin 2 → Plane) (core initialDomain : Set Plane)
    {n : ℕ} (base : Level volume w (n + 1)) where
  domain : Set Plane
  domain_open : IsOpen domain
  core_subset : core ⊆ domain
  domain_subset : domain ⊆ initialDomain
  coefficient : Fin 2 → Fin 2 → Plane → ℝ
  data : ForwardSuccessorReadyLookahead m w domain coefficient base

/-- A shrinking look-ahead together with the open plateau on which its final
localized coefficient is exactly the coefficient used to construct the
look-ahead.  Compact support and smoothness are retained explicitly so the
result can serve as the coefficient input of the next diagonal stage. -/
structure ShrinkingReadyPlateau
    (m : ℕ) (w : Fin 2 → Plane) (core initialDomain : Set Plane)
    (reference : Fin 2 → Fin 2 → Plane → ℝ)
    {n : ℕ} (base : Level volume w (n + 1)) where
  lookahead : ShrinkingReadyLookahead m w core initialDomain base
  plateau : Set Plane
  plateau_open : IsOpen plateau
  core_subset : core ⊆ plateau
  plateau_subset : plateau ⊆ lookahead.domain
  coefficient_eq : ∀ i j, Set.EqOn (lookahead.coefficient i j)
    (reference i j) plateau
  coefficient_compact : ∀ i j,
    HasCompactSupport (lookahead.coefficient i j)
  coefficient_smooth : ∀ i j,
    ContDiff ℝ ∞ (lookahead.coefficient i j)

namespace ShrinkingReadyPlateau

/-- Nonvanishing of a selected coefficient survives on the retained
plateau, because the localized and reference matrices agree there. -/
theorem coefficient_ne_zero
    {m : ℕ} {w : Fin 2 → Plane} {core initialDomain : Set Plane}
    {reference : Fin 2 → Fin 2 → Plane → ℝ}
    {n : ℕ} {base : Level volume w (n + 1)}
    (ready : ShrinkingReadyPlateau m w core initialDomain reference base)
    (i j : Fin 2)
    (hne : ∀ x ∈ initialDomain, reference i j x ≠ 0) :
    ∀ x ∈ ready.plateau, ready.lookahead.coefficient i j x ≠ 0 := by
  intro x hx
  rw [ready.coefficient_eq i j hx]
  exact hne x (ready.lookahead.domain_subset (ready.plateau_subset hx))

/-- Uniform ellipticity transfers unchanged to the retained plateau. -/
theorem elliptic_on
    {m : ℕ} {w : Fin 2 → Plane} {core initialDomain : Set Plane}
    {reference : Fin 2 → Fin 2 → Plane → ℝ}
    {n : ℕ} {base : Level volume w (n + 1)}
    (ready : ShrinkingReadyPlateau m w core initialDomain reference base)
    (κ : ℝ)
    (hell : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * reference i j y * ξ j) :
    ∀ y ∈ ready.plateau, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * ready.lookahead.coefficient i j y * ξ j := by
  intro y hy ξ
  simpa only [ready.coefficient_eq _ _ hy] using
    hell y (ready.lookahead.domain_subset (ready.plateau_subset hy)) ξ

end ShrinkingReadyPlateau

/-- Read the two local third columns selected by an analytic step as the
depth-one gradient package of one state in that step's parent level. -/
def childGradientJetDataOfStep
    {n : ℕ} {U : Set Plane} {w : Fin 2 → Plane}
    {level : Level volume w n}
    (step : Level.Step volume w level U) (word : DirectionWord n) :
    FiniteGradientJetData 1 w (level.state word) U :=
  FiniteGradientJetData.ofLocalThirdColumns (level.state word)
    (fun k ↦ step.data word k)

/-- Simultaneously run the analytic gain for every parent/direction pair and
assemble the exact `Level.Step` consumed by `Step.succ`.  The strengthened
conclusion remembers that the returned step uses the supplied inner cutoff;
this equality is needed by the subsequent plateau assembly. -/
theorem exists_step_with_cutoff {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V) :
    ∃ step : Level.Step volume w level patch.V, step.cutoff = ψ := by
  have hcolumn : ∀ word : DirectionWord n, ∀ k : Fin 2,
      Nonempty (GlobalWeakH2State.LocalThirdColumn volume w
        (level.state word) k patch.V) := by
    intro word k
    let cycle := cycles word
    obtain ⟨δ, Bnext, hδ, hBnext, data, hdata⟩ :=
      VariableEllipticWeakArbitraryCycle.exists_localThirdColumn
        patch.η patch.η_smooth patch.K_compact patch.η_support
        patch.V_measurable patch.V_subset patch.η_one
        cycle.loadJet cycle.gradientJet cycle.directions w k
        (level.state word) cycle.gradient_eq cycle.hessian_eq
        (cycle.load_weak k) (cycle.gradient_weak k)
        a patch.a_compact patch.a_smooth cycle.source_memLp
        (cycle.sourceNext_memLp k) cycle.equation
        patch.κ patch.C patch.B patch.D patch.δa patch.κ_pos
        patch.C_nonneg patch.D_nonneg patch.δa_pos patch.η_sq_le_one
        patch.coefficients_continuous patch.quotients_continuous
        patch.elliptic patch.coefficients_sq_le patch.quotients_sq_le
        patch.cutoff_deriv_sq_le patch.δg patch.δg_pos patch.innerShift
    exact ⟨data⟩
  exact ⟨
    { cutoff := ψ
      cutoff_smooth := hψ
      cutoff_compact := hψc
      cutoff_support := hψV
      data := fun word k ↦ Classical.choice (hcolumn word k) }, rfl⟩

/-- Compatibility form of `exists_step_with_cutoff` for callers that need
only existence of a complete analytic step. -/
theorem exists_step {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V) :
    Nonempty (Level.Step volume w level patch.V) := by
  obtain ⟨step, _hcutoff⟩ := exists_step_with_cutoff
    w a level patch cycles ψ hψ hψc hψV
  exact ⟨step⟩

/-- One iterable analytic tower cell.  A genuine elliptic step is constructed
from the equations on the current finite level, its prescribed plateau is
verified from the chosen cutoff, and the absolute gradient bridge is advanced
without losing its source-relevant slots.  The returned equality retains the
actual `Step.succ` provenance needed to construct the next equations. -/
theorem exists_succGradientBridgeWithCutoff
    {m : ℕ} {U : Set Plane} (w : Fin 2 → Plane)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    {baseState : GlobalWeakH2State volume w}
    (bridge : { data : FiniteGradientLevelData m w baseState U //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (targetJet j directions) U })
    (hm : 1 ≤ m)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord m,
      ParentCycleData w a (bridge.1.level.state word))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ U, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w bridge.1.level patch.V //
        step.cutoff = ψ },
      { next : { data : FiniteGradientLevelData (m + 1) w baseState U //
          ∀ j directions, directions.length ≤ 2 →
            Set.EqOn (data.jetData.jet j directions)
              (targetJet j directions) U } //
        next.1.level = step.1.succ volume w }) := by
  obtain ⟨step, hcutoff⟩ := exists_step_with_cutoff
    w a bridge.1.level patch cycles ψ hψ hψc hψV
  let next := FiniteGradientLevelData.succPreservingEqOnTwoOfPositive
    targetJet bridge hm step
      (fun x hx ↦ by simpa [hcutoff] using hψone x hx)
  exact ⟨⟨⟨step, hcutoff⟩, ⟨next, rfl⟩⟩⟩

/-- Every relocalized successor satisfies the correctly differentiated
parent equation on a plateau of the relocalization cutoff.  This is the
semantic bridge between `Step.succ` and the next coefficient-localization
cycle. -/
theorem successorEquationOnPlateau
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2) :
    ∀ φ : Plane → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ueq →
      Integrable (fun x ↦ ∑ i,
        flux a ((step.succ volume w).state
          (DirectionWord.cons k word)).gradient i x *
            fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ (cycles word).nextSource k x * φ x) volume ∧
      (∫ x, ∑ i,
        flux a ((step.succ volume w).state
          (DirectionWord.cons k word)).gradient i x *
            fderiv ℝ φ x (w i)) =
        ∫ x, (cycles word).nextSource k x * φ x := by
  apply (cycles word).differentiatedEquationOnChild hac has k
  intro x hx j
  calc
    ((step.succ volume w).state
        (DirectionWord.cons k word)).gradient j x =
        (level.state word).hessian j k x :=
      step.succ_gradient_on_plateau volume w word k j (hplateau x hx)
    _ = (cycles word).gradientJet j
        (k :: (cycles word).directions) x :=
      congrFun ((cycles word).hessian_eq j k).symm x

/-- Retain the differentiated successor equation and its fresh first source
jet before applying the next coefficient cutoff.  This is the forward
bootstrap object that can later be upgraded when the following analytic
columns become available. -/
def successorLocalEquationFirstJet
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hatoms : ∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume Ueq
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a (k :: (cycles word).directions)))
    (hsource : ∀ x ∈ Ueq,
      SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (equationSource w a (k :: (cycles word).directions)) x =
        (cycles word).nextSource k x) :
    LocalEquationFirstJet w a
      ((step.succ volume w).state (DirectionWord.cons k word)) Ueq where
  loadJet := loadJet
  gradientJet := gradientJet
  directions := k :: (cycles word).directions
  source := (cycles word).nextSource k
  sourceDerivative := fun q ↦
    (cycles word).nextSourceDerivativeUsing loadJet gradientJet k q
  source_eqOn := hsource
  sourceDerivative_eq := fun _ ↦ rfl
  source_memLp := (cycles word).nextSource_memLp hac has k
  source_weak := fun q ↦
    (cycles word).nextSource_hasWeakLineDerivAtOnLocallyL2_using_of_atoms
      has k q loadJet gradientJet (hatoms q) hsource
  equation := successorEquationOnPlateau
    w a level step cycles hac has hplateau word k

/-- Package one relocalized successor as a parent for the next analytic
cycle.  Only a compact-local weak derivative of its differentiated source is
required; the new coefficient cutoff globalizes that derivative. -/
def successorCycleOfLocalSourceDerivative
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (R : Fin 2 → Plane → ℝ)
    (hR : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      ((cycles word).nextSource k) (R q) (w q) Ueq) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  ParentCycleData.ofLocalizedEquationLocalDerivative
    w a ((step.succ volume w).state (DirectionWord.cons k word))
    χ hχ hχc hχU hac has ((cycles word).nextSource k) R
    ((cycles word).nextSource_memLp hac has k) hR
    (successorEquationOnPlateau w a level step cycles hac has
      hplateau word k)

/-- Package a successor using a fresh finite jet for the derivative of its
source.  This is the noncircular interface used when `Step.succ` has just
created the next H² representatives. -/
def successorCycleOfFreshFiniteJet
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (loadJet : List (Fin 2) → Plane → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    (hatoms : ∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume Ueq
      (atomValue loadJet gradientJet) (SourceAtom.next q) (w q)
      (equationSource w a (k :: (cycles word).directions)))
    (hsource : ∀ x ∈ Ueq,
      SmoothLinearExpr.eval (atomValue loadJet gradientJet)
          (equationSource w a (k :: (cycles word).directions)) x =
        (cycles word).nextSource k x) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  (successorLocalEquationFirstJet
    w a level step cycles hac has hplateau word k
      loadJet gradientJet hatoms hsource).toParent
    χ hχ hχc hχU hac has

/-- Build a successor from the canonical next H² level, one genuinely new
load derivative, and local identification of the top gradients.  The finite
source jet and all of its exact atom graphs are assembled internally. -/
def successorCycleOfFreshLevel
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (hlevel : (k :: (cycles word).directions).length = n + 1)
    (nextLoad : Fin 2 → Plane → ℝ)
    (hload : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      ((cycles word).loadJet (k :: (cycles word).directions))
      (nextLoad q) (w q) Ueq)
    (hgradientTop : ∀ j atomDirections
      (hlength : atomDirections.length =
        (k :: (cycles word).directions).length),
      Set.EqOn
        (((step.succ volume w).state
          ⟨atomDirections, hlength.trans hlevel⟩).gradient j)
        ((cycles word).gradientJet j atomDirections) Ueq) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) := by
  have hdata := (cycles word).freshFiniteJet_sourceData_of_level k
    (step.succ volume w) hlevel nextLoad hload hgradientTop
  exact successorCycleOfFreshFiniteJet
    w a level step cycles hac has hplateau χ hχ hχc hχU word k
    (finiteLoadExtension (cycles word).loadJet
      (k :: (cycles word).directions) nextLoad)
    (finiteGradientExtension w (cycles word).gradientJet
      (step.succ volume w)) hdata.1 hdata.2

/-- Retain the local equation of a successor for the normal post-localization
invariant `directions = []`.  The two immediate children of the selected
parent form the required relative order-one H² level, so the only analytic
premise left is the next derivative of the current load. -/
def successorLocalEquationFirstJetOfResetSource
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (hdirections : (cycles word).directions = [])
    (nextLoad : Fin 2 → Plane → ℝ)
    (hload : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      ((cycles word).loadJet [k]) (nextLoad q) (w q) Ueq) :
    LocalEquationFirstJet w a
      ((step.succ volume w).state (DirectionWord.cons k word)) Ueq := by
  let childLevel := oneDirectionChildLevel w step word
  have hlevel : (k :: (cycles word).directions).length = 1 := by
    simp [hdirections]
  have hload' : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      ((cycles word).loadJet (k :: (cycles word).directions))
      (nextLoad q) (w q) Ueq := by
    simpa [hdirections] using hload
  have hgradientTop : ∀ j atomDirections
      (hlength : atomDirections.length =
        (k :: (cycles word).directions).length),
      Set.EqOn
        ((childLevel.state ⟨atomDirections, hlength.trans hlevel⟩).gradient j)
        ((cycles word).gradientJet j atomDirections) Ueq := by
    intro j atomDirections hlength
    exact (cycles word).oneDirectionChildLevel_gradient_eqOn_of_directions_eq_nil
      level step word hdirections hplateau j atomDirections
        (hlength.trans hlevel)
  have hdata := (cycles word).freshFiniteJet_sourceData_of_level k
    childLevel hlevel nextLoad hload' hgradientTop
  exact successorLocalEquationFirstJet
    w a level step cycles hac has hplateau word k
    (finiteLoadExtension (cycles word).loadJet
      (k :: (cycles word).directions) nextLoad)
    (finiteGradientExtension w (cycles word).gradientJet childLevel)
    hdata.1 hdata.2

/-- A depth-two load-ready reset parent produces a successor whose retained
equation already carries every load graph needed for its next source layer.
The canonical finite load extension is definitionally replaced by the
parent's own jet using `finiteLoadExtension_self`. -/
def successorLocalEquationWithLoadDataOfResetSource
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2) :
    LocalEquationFirstJet.WithLoadData w a
      ((step.succ volume w).state (DirectionWord.cons k word)) Ueq := by
  let parentCycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word) :=
    fun word ↦ (cycles word).cycle
  let childLevel := oneDirectionChildLevel w step word
  have hlevel : (k :: (parentCycles word).directions).length = 1 := by
    simp [parentCycles, (cycles word).directions_eq_nil]
  have hload : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      ((parentCycles word).loadJet (k :: (parentCycles word).directions))
      ((parentCycles word).loadJet
        (q :: k :: (parentCycles word).directions)) (w q) Ueq := by
    intro q
    have hm1 : 1 ≤ m := by omega
    have hglobal := (cycles word).load_ready q [k] (by simpa using hm1)
    simpa [parentCycles, (cycles word).directions_eq_nil] using
      hglobal.restrict (Set.subset_univ Ueq)
  have hgradientTop : ∀ j atomDirections
      (hlength : atomDirections.length =
        (k :: (parentCycles word).directions).length),
      Set.EqOn
        ((childLevel.state ⟨atomDirections, hlength.trans hlevel⟩).gradient j)
        ((parentCycles word).gradientJet j atomDirections) Ueq := by
    intro j atomDirections hlength
    exact (parentCycles word).oneDirectionChildLevel_gradient_eqOn_of_directions_eq_nil
        level step word (cycles word).directions_eq_nil hplateau
        j atomDirections (hlength.trans hlevel)
  have hdata := (parentCycles word).freshFiniteJet_sourceData_of_level k
    childLevel hlevel
    (fun q ↦ (parentCycles word).loadJet
      (q :: k :: (parentCycles word).directions)) hload hgradientTop
  let gradientJet := finiteGradientExtension w
    (parentCycles word).gradientJet childLevel
  have hatoms : ∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume Ueq
      (atomValue (parentCycles word).loadJet gradientJet)
      (SourceAtom.next q) (w q)
      (equationSource w a (k :: (parentCycles word).directions)) := by
    simpa [gradientJet] using hdata.1
  have hsource : ∀ x ∈ Ueq,
      SmoothLinearExpr.eval
          (atomValue (parentCycles word).loadJet gradientJet)
          (equationSource w a (k :: (parentCycles word).directions)) x =
        (parentCycles word).nextSource k x := by
    intro x hx
    simpa [gradientJet] using hdata.2 hx
  let seed := successorLocalEquationFirstJet
    w a level step parentCycles hac has hplateau word k
      (parentCycles word).loadJet gradientJet hatoms hsource
  refine
    { seed := seed
      loadData :=
        { jet := (parentCycles word).loadJet
          weak := ?_ }
      load_eq := ?_ }
  · intro q atomDirections hlength
    have hbound : atomDirections.length ≤ m := by
      have hseed : seed.directions.length + 1 = 2 := by
        simp [seed, successorLocalEquationFirstJet, parentCycles,
          (cycles word).directions_eq_nil]
      rw [hseed] at hlength
      exact hlength.trans hm
    exact ((cycles word).load_ready q atomDirections hbound).restrict
      (Set.subset_univ Ueq)
  · intro atomDirections _hlength x _hx
    rfl

/-- General depth-consuming child transition once the genuine absolute
gradient tower has reached depth `m + 1`.  A load-ready reset parent of that
depth produces a load-ready child of depth `m`; no source derivative is
supplied externally. -/
def successorLoadReadyCycleOfAbsoluteBridge
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (bridge : { data : FiniteGradientLevelData (m + 1) w
        (level.state word) Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (finiteGradientExtension w (cycles word).cycle.gradientJet
            (oneDirectionChildLevel w step word) j directions) Ueq })
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    LoadReadyCycleData m w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) := by
  have htwo : 2 ≤ m + 1 := by omega
  let retained := successorLocalEquationWithLoadDataOfResetSource
    w a level step cycles htwo hac has hplateau word k
  apply retained.seed.toLoadReadyOfFiniteJetData m χ hχ hχc hχU hac has
    ((cycles word).toFiniteLoadJetData (U := Ueq)) bridge.1.jetData
    (by
      simp [retained, successorLocalEquationWithLoadDataOfResetSource,
        successorLocalEquationFirstJet, (cycles word).directions_eq_nil]
      omega)
    (ParentCycleData.childGradientJetDataOfAbsoluteBridge
      level step word (cycles word).cycle bridge k)
  · intro atomDirections _hlength x _hx
    rfl
  · intro j atomDirections hlength
    have hbridge := bridge.2 j atomDirections (by
      simpa [retained, successorLocalEquationWithLoadDataOfResetSource,
        successorLocalEquationFirstJet,
        (cycles word).directions_eq_nil] using hlength)
    simpa [retained, successorLocalEquationWithLoadDataOfResetSource,
      successorLocalEquationFirstJet] using hbridge

/-- Family form of the general depth-consuming transition.  Each parent may
use its own genuine relative gradient tower; the head/tail decomposition
covers every child at the next global level. -/
def successorLoadReadyCyclesOfAbsoluteBridges
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (bridges : ∀ word : DirectionWord n,
      { data : FiniteGradientLevelData (m + 1) w
          (level.state word) Ueq //
        ∀ j directions, directions.length ≤ 2 →
          Set.EqOn (data.jetData.jet j directions)
            (finiteGradientExtension w (cycles word).cycle.gradientJet
              (oneDirectionChildLevel w step word) j directions) Ueq })
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    ∀ child : DirectionWord (n + 1),
      LoadReadyCycleData m w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) := by
  intro child
  rw [← DirectionWord.cons_head_tail child]
  exact successorLoadReadyCycleOfAbsoluteBridge
    w a level step cycles hm hac has hplateau
      (DirectionWord.tail child) (DirectionWord.head child)
      (bridges (DirectionWord.tail child)) χ hχ hχc hχU

/-- Read the depth-`m+1` absolute gradient bridge above one reset parent from
a concrete chain of `m` ambient global steps.  The chain begins at the actual
successor level of the parent's first step, so all states used by the source
constructor retain their analytic provenance. -/
def absoluteGradientBridgeOfGlobalStepChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (word : DirectionWord n)
    (cycle : ParentCycleData w a (level.state word))
    (hdirections : cycle.directions = [])
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    {top : Level volume w (n + (1 + m))}
    (chain : GlobalPlateauStepChain w Ueq (n := n) (r := 1)
      (step.succ volume w) m top) :
    { data : FiniteGradientLevelData (m + 1) w
        (level.state word) Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (finiteGradientExtension w cycle.gradientJet
            (oneDirectionChildLevel w step word) j directions) Ueq } := by
  let initial :=
    cycle.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
      level step word hdirections hplateau
  let advanced := chain.advanceDescendantBridge
    (finiteGradientExtension w cycle.gradientJet
      (oneDirectionChildLevel w step word))
    initial (by omega) word (by
      change oneDirectionChildLevel w step word =
        descendantLevel w (step.succ volume w) word
      exact (descendantLevel_one_eq_oneDirectionChildLevel
        w step word).symm)
  let result := advanced.1
  have hdepth : 1 + m = m + 1 := by omega
  rw [hdepth] at result
  exact result

/-- Family form of `absoluteGradientBridgeOfGlobalStepChain`.  One coherent
ambient chain supplies every parent bridge; no parent may choose an unrelated
look-ahead sequence. -/
def absoluteGradientBridgesOfGlobalStepChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    {top : Level volume w (n + (1 + m))}
    (chain : GlobalPlateauStepChain w Ueq (n := n) (r := 1)
      (step.succ volume w) m top) :
    ∀ word : DirectionWord n,
      { data : FiniteGradientLevelData (m + 1) w
          (level.state word) Ueq //
        ∀ j directions, directions.length ≤ 2 →
          Set.EqOn (data.jetData.jet j directions)
            (finiteGradientExtension w (cycles word).cycle.gradientJet
              (oneDirectionChildLevel w step word) j directions) Ueq } :=
  fun word ↦ absoluteGradientBridgeOfGlobalStepChain
    level step word (cycles word).cycle (cycles word).directions_eq_nil
      hplateau chain

/-- General coherent depth-consuming family transition.  A depth-`m+1`
load-ready family and one genuine global look-ahead chain of length `m`
produce the complete depth-`m` successor family. -/
def successorLoadReadyCyclesOfGlobalStepChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    {top : Level volume w (n + (1 + m))}
    (chain : GlobalPlateauStepChain w Ueq (n := n) (r := 1)
      (step.succ volume w) m top)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    ∀ child : DirectionWord (n + 1),
      LoadReadyCycleData m w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) :=
  successorLoadReadyCyclesOfAbsoluteBridges
    w a level step cycles hm hac has hplateau
      (absoluteGradientBridgesOfGlobalStepChain
        level step cycles hplateau chain)
      χ hχ hχc hχU

/-- Head-first counterpart of `absoluteGradientBridgeOfGlobalStepChain`.
It folds the forward tail directly, avoiding any reassociation of terminal
level indices. -/
def absoluteGradientBridgeOfForwardStepChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (word : DirectionWord n)
    (cycle : ParentCycleData w a (level.state word))
    (hdirections : cycle.directions = [])
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) m) :
    { data : FiniteGradientLevelData (m + 1) w
        (level.state word) Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (finiteGradientExtension w cycle.gradientJet
            (oneDirectionChildLevel w step word) j directions) Ueq } := by
  let initial :=
    cycle.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
      level step word hdirections hplateau
  let advanced := chain.advanceDescendantBridge
    (finiteGradientExtension w cycle.gradientJet
      (oneDirectionChildLevel w step word))
    initial (by omega) word (by
      change oneDirectionChildLevel w step word =
        descendantLevel w (step.succ volume w) word
      exact (descendantLevel_one_eq_oneDirectionChildLevel
        w step word).symm)
  let result := advanced
  have hdepth : 1 + m = m + 1 := by omega
  rw [hdepth] at result
  exact result

/-- One head-first chain supplies the complete family of absolute bridges. -/
def absoluteGradientBridgesOfForwardStepChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) m) :
    ∀ word : DirectionWord n,
      { data : FiniteGradientLevelData (m + 1) w
          (level.state word) Ueq //
        ∀ j directions, directions.length ≤ 2 →
          Set.EqOn (data.jetData.jet j directions)
            (finiteGradientExtension w (cycles word).cycle.gradientJet
              (oneDirectionChildLevel w step word) j directions) Ueq } :=
  fun word ↦ absoluteGradientBridgeOfForwardStepChain
    level step word (cycles word).cycle (cycles word).directions_eq_nil
      hplateau chain

/-- General depth-consuming transition driven by a head-first analytic
chain.  This is the form used by recursive terminal-equation propagation. -/
def successorLoadReadyCyclesOfForwardStepChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) m)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    ∀ child : DirectionWord (n + 1),
      LoadReadyCycleData m w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) :=
  successorLoadReadyCyclesOfAbsoluteBridges
    w a level step cycles hm hac has hplateau
      (absoluteGradientBridgesOfForwardStepChain
        level step cycles hplateau chain)
      χ hχ hχc hχU

namespace ForwardSuccessorReadyLookahead

/-- Couple a head-first chain with the readiness computed from that exact
chain and the first cutoff of its explicit coefficient schedule. -/
def ofForwardChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) m)
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a m) :
    ForwardSuccessorReadyLookahead m w Ueq schedule.firstCoefficient
      (step.succ volume w) where
  chain := chain
  ready := successorLoadReadyCyclesOfForwardStepChain
    a level step cycles hm hac has hplateau chain
      schedule.firstCutoff schedule.firstCutoff_smooth
      schedule.firstCutoff_compact schedule.firstCutoff_support

end ForwardSuccessorReadyLookahead

namespace SuccessorReadyLookahead

/-- Package any genuinely constructed global chain with the successor
readiness derived from that same chain.  The `ready` field is proved by the
depth-consuming theorem; callers cannot insert an unrelated family. -/
def ofGlobalChain
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    {top : Level volume w (n + (1 + m))}
    (chain : GlobalPlateauStepChain w Ueq (n := n) (r := 1)
      (step.succ volume w) m top)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    SuccessorReadyLookahead m w Ueq
      (VariableEllipticCutoffSource.coefficient χ a)
      (step.succ volume w) where
  top := top
  chain := chain
  ready := successorLoadReadyCyclesOfGlobalStepChain
    a level step cycles hm hac has hplateau chain χ hχ hχc hχU

/-- Extend a triangular state by one already constructed terminal analytic
step and a newly proved matching readiness family.  This is the structural
successor used by the forthcoming schedule induction. -/
def snoc
    {n m : ℕ} {Ueq V : Set Plane} {w : Fin 2 → Plane}
    {a b : Fin 2 → Fin 2 → Plane → ℝ}
    {base : Level volume w (n + 1)}
    (data : SuccessorReadyLookahead m w Ueq a base)
    (step : Level.Step volume w data.top V)
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ready : ∀ child : DirectionWord (n + 1),
      LoadReadyCycleData (m + 1) w b (base.state child)) :
    SuccessorReadyLookahead (m + 1) w Ueq b base where
  top := step.succ volume w
  chain := GlobalPlateauStepChain.succ data.chain step hplateau
  ready := ready

/-- Reconstruct the readiness attached to a positive-length prefix from the
exact prefix chain exposed by `unsnoc`.  This is the key diagonal operation:
prefix readiness is recomputed from the original source data rather than
stored as an independent field. -/
def prefixOfSucc
    {n m : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a b : Fin 2 → Fin 2 → Plane → ℝ}
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (data : SuccessorReadyLookahead (m + 1) w Ueq b
      (step.succ volume w))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    SuccessorReadyLookahead m w Ueq
      (VariableEllipticCutoffSource.coefficient χ a)
      (step.succ volume w) := by
  let view := data.chain.unsnoc
  exact ofGlobalChain a level step cycles hm hac has hplateau
    view.previous χ hχ hχc hχU

end SuccessorReadyLookahead

/-- The following analytic step supplies both correctly based gradient
packages for one retained reset-source child: the advanced absolute parent
tower and the child's own local third columns. -/
def successorGradientPackagesOfSecondStep
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (nextStep : Level.Step volume w
      ((ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
        level step word (cycles word).cycle
          (cycles word).directions_eq_nil hplateau).1.level)
      Ueq)
    (hnextPlateau : ∀ x ∈ Ueq,
      nextStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    LocalEquationFirstJet.WithLoadData.GradientPackages
      (successorLocalEquationWithLoadDataOfResetSource
        w a level step cycles hm hac has hplateau word k) := by
  let retained := successorLocalEquationWithLoadDataOfResetSource
    w a level step cycles hm hac has hplateau word k
  let bridge :=
    ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
      level step word (cycles word).cycle
        (cycles word).directions_eq_nil hplateau
  let sourceBridge := FiniteGradientLevelData.succPreservingEqOnTwo
    (finiteGradientExtension w (cycles word).cycle.gradientJet
      (oneDirectionChildLevel w step word))
    bridge nextStep hnextPlateau
  let childWord : DirectionWord 1 := ⟨[k], by simp⟩
  have hstate : bridge.1.level.state childWord =
      (step.succ volume w).state (DirectionWord.cons k word) := by
    rfl
  let childDataRaw := childGradientJetDataOfStep nextStep childWord
  let childData : FiniteGradientJetData 1 w
      ((step.succ volume w).state (DirectionWord.cons k word)) Ueq := by
    rw [← hstate]
    exact childDataRaw
  refine
    { sourceDepth := 2
      sourceBaseState := level.state word
      sourceData := sourceBridge.1.jetData
      sourceDepth_ge := ?_
      childData := childData
      source_eq := ?_ }
  · change retained.seed.directions.length + 1 ≤ 2
    simp [retained, successorLocalEquationWithLoadDataOfResetSource,
      successorLocalEquationFirstJet, (cycles word).directions_eq_nil]
  · intro j atomDirections hlength
    have hbridge := sourceBridge.2 j atomDirections (by
      simpa [retained, successorLocalEquationWithLoadDataOfResetSource,
        successorLocalEquationFirstJet,
        (cycles word).directions_eq_nil] using hlength)
    simpa [retained, successorLocalEquationWithLoadDataOfResetSource,
      successorLocalEquationFirstJet] using hbridge

/-- Nested-domain form of `successorGradientPackagesOfSecondStep`.  The
second analytic step may live on a larger patch while its cutoff is one only
on the smaller domain where the retained equation is upgraded. -/
def successorGradientPackagesOfSecondStepOn
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq Unext V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (nextStep : Level.Step volume w
      ((ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
        level step word (cycles word).cycle
          (cycles word).directions_eq_nil hplateau).1.level)
      Unext)
    (hVU : V ⊆ Ueq) (hVnext : V ⊆ Unext)
    (hnextPlateau : ∀ x ∈ V,
      nextStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    LocalEquationFirstJet.WithLoadData.GradientPackages
      ((successorLocalEquationWithLoadDataOfResetSource
        w a level step cycles hm hac has hplateau word k).restrict hVU) := by
  let retained := successorLocalEquationWithLoadDataOfResetSource
    w a level step cycles hm hac has hplateau word k
  let bridge :=
    ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
      level step word (cycles word).cycle
        (cycles word).directions_eq_nil hplateau
  let bridgeV : { levelData : FiniteGradientLevelData 1 w
      (level.state word) V //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (levelData.jetData.jet j directions)
          (finiteGradientExtension w (cycles word).cycle.gradientJet
            (oneDirectionChildLevel w step word) j directions) V } :=
    ⟨bridge.1.restrict hVU, fun j directions hlength ↦
      (bridge.2 j directions hlength).mono hVU⟩
  let sourceBridge := FiniteGradientLevelData.succPreservingEqOnTwo
    (finiteGradientExtension w (cycles word).cycle.gradientJet
      (oneDirectionChildLevel w step word))
    bridgeV nextStep hnextPlateau
  let childWord : DirectionWord 1 := ⟨[k], by simp⟩
  have hstate : bridge.1.level.state childWord =
      (step.succ volume w).state (DirectionWord.cons k word) := by
    rfl
  let childDataRaw := childGradientJetDataOfStep nextStep childWord
  let childData : FiniteGradientJetData 1 w
      ((step.succ volume w).state (DirectionWord.cons k word)) V := by
    rw [← hstate]
    exact childDataRaw.restrict hVnext
  refine
    { sourceDepth := 2
      sourceBaseState := level.state word
      sourceData := sourceBridge.1.jetData
      sourceDepth_ge := ?_
      childData := childData
      source_eq := ?_ }
  · change (retained.restrict hVU).seed.directions.length + 1 ≤ 2
    simp [retained, successorLocalEquationWithLoadDataOfResetSource,
      successorLocalEquationFirstJet, LocalEquationFirstJet.WithLoadData.restrict,
      LocalEquationFirstJet.restrict, (cycles word).directions_eq_nil]
  · intro j atomDirections hlength
    have hbridge := sourceBridge.2 j atomDirections (by
      simpa [retained, successorLocalEquationWithLoadDataOfResetSource,
        successorLocalEquationFirstJet,
        LocalEquationFirstJet.WithLoadData.restrict,
        LocalEquationFirstJet.restrict,
        (cycles word).directions_eq_nil] using hlength)
    simpa [retained, successorLocalEquationWithLoadDataOfResetSource,
      successorLocalEquationFirstJet,
      LocalEquationFirstJet.WithLoadData.restrict,
      LocalEquationFirstJet.restrict] using hbridge

/-- Close one full forward-bootstrap transition.  A depth-two load-ready
parent, its first analytic step, and the following analytic step produce a
second-ready localized child with no source or gradient witness supplied by
the caller. -/
def successorSecondReadyCycleOfSecondStep
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (nextStep : Level.Step volume w
      ((ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
        level step word (cycles word).cycle
          (cycles word).directions_eq_nil hplateau).1.level)
      Ueq)
    (hnextPlateau : ∀ x ∈ Ueq,
      nextStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  LocalEquationFirstJet.WithLoadData.toSecondReadyOfGradientPackages
    (successorLocalEquationWithLoadDataOfResetSource
      w a level step cycles hm hac has hplateau word k)
    χ hχ hχc hχU hac has
      (successorGradientPackagesOfSecondStep
        w a level step cycles hm hac has hplateau word k
          nextStep hnextPlateau)

/-- Nested-domain forward transition.  The second analytic step is performed
on `Unext`, its plateau is used on `V`, and a fresh coefficient cutoff
supported in `V` prepares the child for the following cycle. -/
def successorSecondReadyCycleOfSecondStepOn
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq Unext V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (word : DirectionWord n) (k : Fin 2)
    (nextStep : Level.Step volume w
      ((ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
        level step word (cycles word).cycle
          (cycles word).directions_eq_nil hplateau).1.level)
      Unext)
    (hVU : V ⊆ Ueq) (hVnext : V ⊆ Unext)
    (hnextPlateau : ∀ x ∈ V,
      nextStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient ζ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  LocalEquationFirstJet.WithLoadData.toSecondReadyOfGradientPackages
    ((successorLocalEquationWithLoadDataOfResetSource
      w a level step cycles hm hac has hplateau word k).restrict hVU)
    ζ hζ hζc hζV hac has
      (successorGradientPackagesOfSecondStepOn
        w a level step cycles hm hac has hplateau word k
          nextStep hVU hVnext hnextPlateau)

/-- A single global look-ahead step upgrades every retained child of the
current level.  Reindexing that step over each parent's two immediate
children removes the former need to choose unrelated second steps parent by
parent. -/
def successorSecondReadyCyclesOfGlobalSecondStepOn
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq Unext V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (nextStep : Level.Step volume w (step.succ volume w) Unext)
    (hVU : V ⊆ Ueq) (hVnext : V ⊆ Unext)
    (hnextPlateau : ∀ x ∈ V,
      nextStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    ∀ child : DirectionWord (n + 1),
      SecondReadyCycleData w
        (VariableEllipticCutoffSource.coefficient ζ a)
        ((step.succ volume w).state child) := by
  intro child
  rw [← DirectionWord.cons_head_tail child]
  exact successorSecondReadyCycleOfSecondStepOn
    w a level step cycles hm hac has hplateau
      (DirectionWord.tail child) (DirectionWord.head child)
      (relativeStepOfSuccessorStep w step nextStep
        (DirectionWord.tail child))
      hVU hVnext hnextPlateau ζ hζ hζc hζV

/-- Flatten the two retained children of one reset parent as the equation
family on its canonical relative level.  This is the exact input family for
the following call to `exists_step_with_cutoff`. -/
def successorRelativeCyclesOfLoadReadyResetSource
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) :
    ∀ relativeWord : DirectionWord 1,
      ParentCycleData w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
          level step word (cycles word).cycle
            (cycles word).directions_eq_nil hplateau).1.level.state
          relativeWord) := by
  intro relativeWord
  change ParentCycleData w
    (VariableEllipticCutoffSource.coefficient χ a)
    ((step.succ volume w).state
      (DirectionWord.cons (DirectionWord.head relativeWord) word))
  exact (successorLocalEquationWithLoadDataOfResetSource
    w a level step cycles hm hac has hplateau word
      (DirectionWord.head relativeWord)).seed.toParent
        χ hχ hχc hχU hac has

/-- Construct the following analytic step for one canonical relative child
level from the flattened retained equations. -/
theorem exists_second_step_for_loadReadyResetParent
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V) :
    ∃ nextStep : Level.Step volume w
        ((ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
          level step word (cycles word).cycle
            (cycles word).directions_eq_nil hplateau).1.level)
        nextPatch.V,
      nextStep.cutoff = ψ :=
  exists_step_with_cutoff w
    (VariableEllipticCutoffSource.coefficient χ a)
    (ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil
      level step word (cycles word).cycle
        (cycles word).directions_eq_nil hplateau).1.level
    nextPatch
    (successorRelativeCyclesOfLoadReadyResetSource
      w a level step cycles hm hac has hplateau χ hχ hχc hχU word)
    ψ hψ hψc hψV

/-- Existence form of the nested two-step transition for one child.  The
following analytic step is constructed from the flattened relative cycles,
then immediately consumed to produce a second-ready child. -/
theorem exists_successorSecondReadyCycleOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    Nonempty (SecondReadyCycleData w
      (VariableEllipticCutoffSource.coefficient ζ a)
      ((step.succ volume w).state (DirectionWord.cons k word))) := by
  obtain ⟨nextStep, hnextCutoff⟩ :=
    exists_second_step_for_loadReadyResetParent
      w a level step cycles hm hac has hplateau χ hχ hχc hχU word
        nextPatch ψ hψ hψc hψV
  exact ⟨successorSecondReadyCycleOfSecondStepOn
    w a level step cycles hm hac has hplateau word k nextStep
      hVU hVpatch
      (fun x hx ↦ by simpa [hnextCutoff] using hψone x hx)
      ζ hζ hζc hζV⟩

/-- Complete nested family stage: every child of a depth-two load-ready
family is upgraded to a second-ready cycle after constructing its canonical
relative analytic step. -/
theorem exists_successorSecondReadyCyclesOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    Nonempty (∀ child : DirectionWord (n + 1),
      SecondReadyCycleData w
        (VariableEllipticCutoffSource.coefficient ζ a)
        ((step.succ volume w).state child)) := by
  refine ⟨fun child ↦ ?_⟩
  rw [← DirectionWord.cons_head_tail child]
  exact Classical.choice (exists_successorSecondReadyCycleOfLoadReady
    w a level step cycles hm hac has hplateau χ hχ hχc hχU
      (DirectionWord.tail child) (DirectionWord.head child)
      nextPatch ψ hψ hψc hψV hVU hVpatch hψone ζ hζ hζc hζV)

/-- Flatten a retained reset-source successor through the chosen coefficient
cutoff.  The retained constructor above remains available for the following
analytic upgrade. -/
def successorCycleOfResetSource
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (hdirections : (cycles word).directions = [])
    (nextLoad : Fin 2 → Plane → ℝ)
    (hload : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      ((cycles word).loadJet [k]) (nextLoad q) (w q) Ueq) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  (successorLocalEquationFirstJetOfResetSource
    w a level step cycles hac has hplateau word k
      hdirections nextLoad hload).toParent
    χ hχ hχc hχU hac has

/-- Build one successor directly from its current-load derivative and local
identifications with the complete successor H² level.  All top gradient
weak graphs are read from that level; no separate gradient regularity
hypothesis remains. -/
def successorCycleOfLoadAndLevelIdentifications
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (hlevel : (k :: (cycles word).directions).length = n + 1)
    (hloadCurrent : ∀ q, HasWeakLineDerivAtOnLocallyL2 volume
      ((cycles word).loadJet (k :: (cycles word).directions))
      ((cycles word).loadJet (q :: k :: (cycles word).directions))
      (w q) Ueq)
    (hgradient : ∀ j atomDirections
      (hlength : atomDirections.length =
        (k :: (cycles word).directions).length) x,
      x ∈ Ueq →
      ((step.succ volume w).state
        ⟨atomDirections, hlength.trans hlevel⟩).gradient j x =
          (cycles word).gradientJet j atomDirections x)
    (hhessian : ∀ q j atomDirections
      (hlength : atomDirections.length =
        (k :: (cycles word).directions).length) x,
      x ∈ Ueq →
      ((step.succ volume w).state
        ⟨atomDirections, hlength.trans hlevel⟩).hessian j q x =
          (cycles word).gradientJet j (q :: atomDirections) x) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  successorCycleOfLocalSourceDerivative
    w a level step cycles hac has hplateau χ hχ hχc hχU word k
    (fun q ↦ (cycles word).nextSourceDerivative k q)
    (fun q ↦ (cycles word).nextSource_hasWeakLineDerivAtOnLocallyL2_of_level
      has k q (step.succ volume w) hlevel (hloadCurrent q)
      hgradient (hhessian q))

/-- Exact-atom successor constructor.  Its premises mention only atoms that
actually occur in the selected recursive source expression. -/
def successorCycleOfFiniteAtomExtension
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (hatoms : ∀ q, SmoothLinearExpr.AtomsHaveWeakDerivative volume Ueq
      (atomValue (cycles word).loadJet (cycles word).gradientJet)
      (SourceAtom.next q) (w q)
      (equationSource w a (k :: (cycles word).directions))) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  successorCycleOfLocalSourceDerivative
    w a level step cycles hac has hplateau χ hχ hχc hχU word k
    (fun q ↦ (cycles word).nextSourceDerivative k q)
    (fun q ↦ (cycles word).nextSource_hasWeakLineDerivAtOnLocallyL2_of_atoms
      has k q (hatoms q))

/-- Package a relocalized successor from the exact finite jet extension at
the next source order.  The local source derivative is derived internally;
callers do not provide it as an opaque regularity hypothesis. -/
def successorCycleOfFiniteJetExtension
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (word : DirectionWord n) (k : Fin 2)
    (hload : ∀ q atomDirections,
      atomDirections.length ≤
          (k :: (cycles word).directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        ((cycles word).loadJet atomDirections)
        ((cycles word).loadJet (q :: atomDirections)) (w q) Ueq)
    (hgradient : ∀ q j atomDirections,
      atomDirections.length ≤
          (k :: (cycles word).directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        ((cycles word).gradientJet j atomDirections)
        ((cycles word).gradientJet j (q :: atomDirections)) (w q) Ueq) :
    ParentCycleData w
      (VariableEllipticCutoffSource.coefficient χ a)
      ((step.succ volume w).state (DirectionWord.cons k word)) :=
  successorCycleOfLocalSourceDerivative
    w a level step cycles hac has hplateau χ hχ hχc hχU word k
    (fun q ↦ (cycles word).nextSourceDerivative k q)
    (fun q ↦ (cycles word).nextSource_hasWeakLineDerivAtOnLocallyL2
      has k q (hload q) (hgradient q))

/-- Assemble the complete family of successor parent cycles once the exact
finite jet extension is available for every parent/direction pair.  The
canonical head/tail decomposition ensures that every word of level `n + 1`
is covered. -/
def successorCyclesOfFiniteJetExtension
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (hload : ∀ word : DirectionWord n, ∀ k q atomDirections,
      atomDirections.length ≤
          (k :: (cycles word).directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        ((cycles word).loadJet atomDirections)
        ((cycles word).loadJet (q :: atomDirections)) (w q) Ueq)
    (hgradient : ∀ word : DirectionWord n, ∀ k q j atomDirections,
      atomDirections.length ≤
          (k :: (cycles word).directions).length →
      HasWeakLineDerivAtOnLocallyL2 volume
        ((cycles word).gradientJet j atomDirections)
        ((cycles word).gradientJet j (q :: atomDirections)) (w q) Ueq) :
    ∀ child : DirectionWord (n + 1),
      ParentCycleData w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) := by
  intro child
  rw [← DirectionWord.cons_head_tail child]
  exact successorCycleOfFiniteJetExtension
    w a level step cycles hac has hplateau χ hχ hχc hχU
      (DirectionWord.tail child) (DirectionWord.head child)
      (hload (DirectionWord.tail child) (DirectionWord.head child))
      (hgradient (DirectionWord.tail child) (DirectionWord.head child))

/-- Exact-atom assembly for the complete successor family. -/
def successorCyclesOfFiniteAtomExtension
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (hatoms : ∀ word : DirectionWord n, ∀ k q,
      SmoothLinearExpr.AtomsHaveWeakDerivative volume Ueq
        (atomValue (cycles word).loadJet (cycles word).gradientJet)
        (SourceAtom.next q) (w q)
        (equationSource w a (k :: (cycles word).directions))) :
    ∀ child : DirectionWord (n + 1),
      ParentCycleData w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) := by
  intro child
  rw [← DirectionWord.cons_head_tail child]
  exact successorCycleOfFiniteAtomExtension
    w a level step cycles hac has hplateau χ hχ hχc hχU
      (DirectionWord.tail child) (DirectionWord.head child)
      (hatoms (DirectionWord.tail child) (DirectionWord.head child))

/-- Assemble the complete successor family from the canonical next H² level.
For each parent and new direction, callers provide only the next load slice
and local equality of the top gradients. -/
def successorCyclesOfFreshLevel
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (hlevel : ∀ word : DirectionWord n, ∀ k,
      (k :: (cycles word).directions).length = n + 1)
    (nextLoad : ∀ _word : DirectionWord n, Fin 2 → Fin 2 → Plane → ℝ)
    (hload : ∀ word : DirectionWord n, ∀ k q,
      HasWeakLineDerivAtOnLocallyL2 volume
        ((cycles word).loadJet (k :: (cycles word).directions))
        (nextLoad word k q) (w q) Ueq)
    (hgradientTop : ∀ word : DirectionWord n, ∀ k j atomDirections
      (hlength : atomDirections.length =
        (k :: (cycles word).directions).length),
      Set.EqOn
        (((step.succ volume w).state
          ⟨atomDirections, hlength.trans (hlevel word k)⟩).gradient j)
        ((cycles word).gradientJet j atomDirections) Ueq) :
    ∀ child : DirectionWord (n + 1),
      ParentCycleData w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) := by
  intro child
  rw [← DirectionWord.cons_head_tail child]
  exact successorCycleOfFreshLevel
    w a level step cycles hac has hplateau χ hχ hχc hχU
      (DirectionWord.tail child) (DirectionWord.head child)
      (hlevel (DirectionWord.tail child) (DirectionWord.head child))
      (nextLoad (DirectionWord.tail child) (DirectionWord.head child))
      (hload (DirectionWord.tail child) (DirectionWord.head child))
      (hgradientTop (DirectionWord.tail child) (DirectionWord.head child))

/-- Retain the complete family of local successor equations for cycles reset
by coefficient localization.  All gradient compatibility is derived from the
plateau identities of `Step.succ`; only the finite family of next-load
derivatives is supplied. -/
def successorLocalEquationFirstJetsOfResetSource
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (hdirections : ∀ word : DirectionWord n,
      (cycles word).directions = [])
    (nextLoad : ∀ _word : DirectionWord n, Fin 2 → Fin 2 → Plane → ℝ)
    (hload : ∀ word : DirectionWord n, ∀ k q,
      HasWeakLineDerivAtOnLocallyL2 volume
        ((cycles word).loadJet [k]) (nextLoad word k q) (w q) Ueq) :
    ∀ child : DirectionWord (n + 1),
      LocalEquationFirstJet w a
        ((step.succ volume w).state child) Ueq := by
  intro child
  rw [← DirectionWord.cons_head_tail child]
  exact successorLocalEquationFirstJetOfResetSource
    w a level step cycles hac has hplateau
      (DirectionWord.tail child) (DirectionWord.head child)
      (hdirections (DirectionWord.tail child))
      (nextLoad (DirectionWord.tail child) (DirectionWord.head child))
      (hload (DirectionWord.tail child) (DirectionWord.head child))

/-- Complete retained successor family with its next finite load layer.
Depth two is exactly what one further derivative of every order-one child
source consumes. -/
def successorLocalEquationWithLoadDataOfLoadReadyResetSource
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    ∀ child : DirectionWord (n + 1),
      LocalEquationFirstJet.WithLoadData w a
        ((step.succ volume w).state child) Ueq := by
  intro child
  rw [← DirectionWord.cons_head_tail child]
  exact successorLocalEquationWithLoadDataOfResetSource
    w a level step cycles hm hac has hplateau
      (DirectionWord.tail child) (DirectionWord.head child)

/-- Complete flattened successor assembly for cycles reset by coefficient
localization. -/
def successorCyclesOfResetSource
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      ParentCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (hdirections : ∀ word : DirectionWord n,
      (cycles word).directions = [])
    (nextLoad : ∀ _word : DirectionWord n, Fin 2 → Fin 2 → Plane → ℝ)
    (hload : ∀ word : DirectionWord n, ∀ k q,
      HasWeakLineDerivAtOnLocallyL2 volume
        ((cycles word).loadJet [k]) (nextLoad word k q) (w q) Ueq) :
    ∀ child : DirectionWord (n + 1),
      ParentCycleData w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) := fun child ↦
  (successorLocalEquationFirstJetsOfResetSource
    w a level step cycles hac has hplateau hdirections nextLoad hload
      child).toParent χ hχ hχc hχU hac has

/-- A second-ready reset family supplies every retained successor equation
from its genuine `[q, k]` load slots, with no external source derivative. -/
def successorLocalEquationFirstJetsOfSecondReadyResetSource
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    ∀ child : DirectionWord (n + 1),
      LocalEquationFirstJet w a
        ((step.succ volume w).state child) Ueq :=
  successorLocalEquationFirstJetsOfResetSource w a level step
    (fun word ↦ (cycles word).cycle) hac has hplateau
    (fun word ↦ (cycles word).directions_eq_nil)
    (fun word k q ↦ (cycles word).cycle.loadJet [q, k])
    (fun word k q ↦
      ((cycles word).load_second k q).restrict (Set.subset_univ Ueq))

/-- A second-ready reset family has no external source-derivative premise:
the next load is the genuine `[q, k]` slot of each parent's finite jet. -/
def successorCyclesOfSecondReadyResetSource
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    ∀ child : DirectionWord (n + 1),
      ParentCycleData w
        (VariableEllipticCutoffSource.coefficient χ a)
        ((step.succ volume w).state child) := fun child ↦
  (successorLocalEquationFirstJetsOfSecondReadyResetSource
    w a level step cycles hac has hplateau child).toParent
      χ hχ hχc hχU hac has

/-- Base case of the triangular look-ahead invariant.  A positive-depth
reset family produces genuine depth-zero successor readiness, while the
look-ahead chain itself has length zero and hence introduces no analytic
witness beyond the already supplied current step. -/
def successorReadyLookaheadZeroOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    SuccessorReadyLookahead 0 w Ueq
      (VariableEllipticCutoffSource.coefficient χ a)
      (step.succ volume w) := by
  let parents := successorCyclesOfSecondReadyResetSource
    w a level step (fun word ↦ (cycles word).toSecondReady hm)
      hac has hplateau χ hχ hχc hχU
  exact
    { top := step.succ volume w
      chain := GlobalPlateauStepChain.nil
      ready := fun child ↦
        (parents child).toLoadReadyZeroOfDirectionsEqNil (by rfl) }

/-- Head-first zero case of the triangular invariant, with the same genuine
zeroth weak load graph as the snoc-oriented public form. -/
def forwardSuccessorReadyLookaheadZeroOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    ForwardSuccessorReadyLookahead 0 w Ueq
      (VariableEllipticCutoffSource.coefficient χ a)
      (step.succ volume w) := by
  let data := successorReadyLookaheadZeroOfLoadReady
    w a level step cycles hm hac has hplateau χ hχ hχc hχU
  exact
    { chain := ForwardPlateauStepChain.nil
      ready := data.ready }

/-- Construct the shrinking-domain recursion base on any open neighborhood
of the fixed compact core. -/
theorem shrinkingReadyLookaheadZero_nonempty
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq core : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core) (Ueq_open : IsOpen Ueq)
    (core_subset : core ⊆ Ueq) :
    Nonempty (ShrinkingReadyLookahead 0 w core Ueq
      (step.succ volume w)) := by
  obtain ⟨ζ, hζ, hζc, hζU, _hζone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      core_compact Ueq_open core_subset
  exact ⟨
    { domain := Ueq
      domain_open := Ueq_open
      core_subset := core_subset
      domain_subset := Set.Subset.rfl
      coefficient := VariableEllipticCutoffSource.coefficient ζ a
      data := forwardSuccessorReadyLookaheadZeroOfLoadReady
        w a level step cycles hm hac has hplateau ζ hζ hζc hζU }⟩

/-- The shrinking base case with the coefficient plateau retained. -/
theorem shrinkingReadyPlateauZero_nonempty
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq core : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core) (Ueq_open : IsOpen Ueq)
    (core_subset : core ⊆ Ueq) :
    Nonempty (ShrinkingReadyPlateau 0 w core Ueq a
      (step.succ volume w)) := by
  obtain ⟨ζ, hζ, hζc, hζU, hζone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      core_compact Ueq_open core_subset
  let next : ShrinkingReadyLookahead 0 w core Ueq
      (step.succ volume w) :=
    { domain := Ueq
      domain_open := Ueq_open
      core_subset := core_subset
      domain_subset := Set.Subset.rfl
      coefficient := VariableEllipticCutoffSource.coefficient ζ a
      data := forwardSuccessorReadyLookaheadZeroOfLoadReady
        w a level step cycles hm hac has hplateau ζ hζ hζc hζU }
  let O : Set Plane := interior {x | ζ x = 1}
  have hcoreO : core ⊆ O := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr
      (eventually_nhdsSet_iff_forall.mp hζone x hx)
  have hOU : O ⊆ Ueq := by
    intro x hx
    have hζx : ζ x = 1 :=
      (interior_subset (s := {x : Plane | ζ x = 1})) hx
    exact hζU (subset_tsupport ζ (by
      change ζ x ≠ 0
      rw [hζx]
      norm_num))
  exact ⟨
    { lookahead := next
      plateau := O
      plateau_open := isOpen_interior
      core_subset := hcoreO
      plateau_subset := hOU
      coefficient_eq := by
        intro i j x hx
        have hζx : ζ x = 1 :=
          (interior_subset (s := {x : Plane | ζ x = 1})) hx
        simp only [next, VariableEllipticCutoffSource.coefficient, hζx, one_mul]
      coefficient_compact :=
        VariableEllipticCutoffSource.coefficient_hasCompactSupport a hζc
      coefficient_smooth :=
        VariableEllipticCutoffSource.coefficient_contDiff a hζ has }⟩

/-- Propagate a finite source-depth budget through an arbitrary head-first
analytic chain all the way to its terminal level.  Readiness drops by one at
each stored step; after the chain is exhausted the genuine depth-one base
case produces `LoadReady 0`.  Every coefficient change comes from the
corresponding explicit cutoff in `schedule`. -/
def terminalLoadReadyZeroOfForwardChain
    {n s : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) s)
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s) :
    ∀ word : DirectionWord chain.terminalLevel.1,
      LoadReadyCycleData 0 w schedule.finalCoefficient
        (chain.terminalLevel.2.state word) := by
  cases chain with
  | nil =>
      cases schedule with
      | last _ χ hχ hχc hχU =>
          exact (successorReadyLookaheadZeroOfLoadReady
            w a level step cycles (by omega) hac has hplateau
              χ hχ hχc hχU).ready
  | @cons p s base V first firstPlateau tail =>
      cases schedule with
      | cons χ hχ hχc hχU tailSchedule =>
          let childCycles := successorLoadReadyCyclesOfForwardStepChain
            a level step cycles (m := s + 1) (by omega) hac has hplateau
              (ForwardPlateauStepChain.cons first firstPlateau tail)
              χ hχ hχc hχU
          exact terminalLoadReadyZeroOfForwardChain
            (VariableEllipticCutoffSource.coefficient χ a)
            (step.succ volume w) first childCycles
            (VariableEllipticCutoffSource.coefficient_hasCompactSupport a hχc)
            (VariableEllipticCutoffSource.coefficient_contDiff a hχ has)
            firstPlateau tail tailSchedule

/-- Use the terminal depth-zero equations to perform the next genuine
analytic construction.  Thus an arbitrary finite forward chain can be
extended at its actual terminal level once patch data for the final localized
coefficient matrix is supplied. -/
theorem exists_terminalStep_ofForwardChain
    {n s : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) s)
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (patch : PatchData w schedule.finalCoefficient)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V) :
    ∃ nextStep : Level.Step volume w chain.terminalLevel.2 patch.V,
      nextStep.cutoff = ψ := by
  let terminalReady := terminalLoadReadyZeroOfForwardChain
    a level step cycles hac has hplateau chain schedule
  exact exists_step_with_cutoff w schedule.finalCoefficient
    chain.terminalLevel.2 patch (fun word ↦ (terminalReady word).cycle)
      ψ hψ hψc hψV

/-- Construct and retain the exact terminal extension of an arbitrary finite
head-first chain. -/
theorem terminalExtension_nonempty_ofForwardChain
    {n s : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) s)
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (patch : PatchData w schedule.finalCoefficient)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψPlateau : ∀ x ∈ Ueq,
      ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (ForwardPlateauStepChain.TerminalExtension
      chain patch.V ψ) := by
  obtain ⟨nextStep, hcutoff⟩ := exists_terminalStep_ofForwardChain
    a level step cycles hac has hplateau chain schedule patch
      ψ hψ hψc hψV
  refine ⟨{ step := nextStep, cutoff_eq := hcutoff, plateau := ?_ }⟩
  intro x hx
  simpa only [hcutoff] using hψPlateau x hx

/-- Construct the next analytic step on a strictly smaller plateau.  The
terminal equations are produced on `Ueq`, while the old prefix is restricted
to `Vnext` before the new step is appended.  This separation is essential for
constructible nested cutoffs. -/
theorem terminalExtensionOn_nonempty_ofForwardChain
    {n s : ℕ} {U Ueq Vnext : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (chain : ForwardPlateauStepChain w Ueq
      (step.succ volume w) s)
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (patch : PatchData w schedule.finalCoefficient)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hVnext : Vnext ⊆ Ueq)
    (hψPlateau : ∀ x ∈ Vnext,
      ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (ForwardPlateauStepChain.TerminalExtension
      (chain.restrict hVnext) patch.V ψ) := by
  obtain ⟨nextStep, hcutoff⟩ := exists_terminalStep_ofForwardChain
    a level step cycles hac has hplateau chain schedule patch
      ψ hψ hψc hψV
  let nextStep' : Level.Step volume w
      (chain.restrict hVnext).terminalLevel.2 patch.V :=
    ForwardPlateauStepChain.castStep
      (chain.terminalLevel_restrict hVnext) nextStep
  have hcutoff' : nextStep'.cutoff = ψ := by
    simpa only [nextStep', ForwardPlateauStepChain.castStep_cutoff] using hcutoff
  refine ⟨{ step := nextStep', cutoff_eq := hcutoff', plateau := ?_ }⟩
  intro x hx
  simpa only [hcutoff'] using hψPlateau x hx

/-- General analytic successor for the triangular head-first invariant.  A
depth `s + 2` root family first supplies the depth `s + 1` terminal
construction along the retained chain, then the full depth is folded through
the extended chain to recompute matching first-successor readiness. -/
theorem ForwardSuccessorReadyLookahead.successor_nonempty
    {n s : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData ((s + 1) + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    (data : ForwardSuccessorReadyLookahead s w Ueq
      schedule.firstCoefficient (step.succ volume w))
    (patch : PatchData w schedule.finalCoefficient)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψPlateau : ∀ x ∈ Ueq,
      ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (ForwardSuccessorReadyLookahead (s + 1) w Ueq
      schedule.firstCoefficient (step.succ volume w)) := by
  let shallow : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word) :=
    fun word ↦ (cycles word).mono (by omega)
  obtain ⟨extension⟩ := terminalExtension_nonempty_ofForwardChain
    a level step shallow hac has hplateau data.chain schedule patch
      ψ hψ hψc hψV hψPlateau
  let extended := extension.extendedChain
  exact ⟨
    { chain := extended
      ready := successorLoadReadyCyclesOfForwardStepChain
        a level step cycles (by omega) hac has hplateau extended
          schedule.firstCutoff schedule.firstCutoff_smooth
          schedule.firstCutoff_compact schedule.firstCutoff_support }⟩

/-- Constructible shrinking-domain successor.  Terminal equations use the
old domain `Ueq`; the new analytic step is plateaued on `Vnext`, and matching
readiness is recomputed with a fresh source cutoff supported in `Vnext`. -/
theorem ForwardSuccessorReadyLookahead.successorOn_nonempty
    {n s : ℕ} {U Ueq Vnext : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData ((s + 1) + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (schedule : ForwardCoefficientCutoffSchedule w Ueq a s)
    {b : Fin 2 → Fin 2 → Plane → ℝ}
    (data : ForwardSuccessorReadyLookahead s w Ueq b
      (step.succ volume w))
    (patch : PatchData w schedule.finalCoefficient)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hVnext : Vnext ⊆ Ueq)
    (hψPlateau : ∀ x ∈ Vnext,
      ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ Vnext) :
    Nonempty (ForwardSuccessorReadyLookahead (s + 1) w Vnext
      (VariableEllipticCutoffSource.coefficient ζ a)
      (step.succ volume w)) := by
  let shallow : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word) :=
    fun word ↦ (cycles word).mono (by omega)
  obtain ⟨extension⟩ := terminalExtensionOn_nonempty_ofForwardChain
    a level step shallow hac has hplateau data.chain schedule patch
      ψ hψ hψc hψV hVnext hψPlateau
  let extended := extension.extendedChain
  exact ⟨
    { chain := extended
      ready := successorLoadReadyCyclesOfForwardStepChain
        a level step cycles (by omega) hac has
          (fun x hx ↦ hplateau x (hVnext hx)) extended
          ζ hζ hζc hζV }⟩

/-- One completely constructed successor of the shrinking-domain recursion
state. -/
theorem ShrinkingReadyLookahead.successor_nonempty
    {n s : ℕ} {U initialDomain core : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData ((s + 1) + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (initialPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    (state : ShrinkingReadyLookahead s w core initialDomain
      (step.succ volume w)) :
    Nonempty (ShrinkingReadyLookahead (s + 1) w core initialDomain
      (step.succ volume w)) := by
  obtain ⟨cell⟩ := ShrinkingLookaheadCell.nonempty s w a has
    core_compact state.domain_open state.core_subset κ κ_pos
      (fun y hy ↦ elliptic_on y (state.domain_subset hy))
  obtain ⟨nextData⟩ :=
    ForwardSuccessorReadyLookahead.successorOn_nonempty
      a level step cycles hac has
      (fun x hx ↦ initialPlateau x (state.domain_subset hx))
      cell.schedule state.data cell.patch
      cell.analyticCutoff cell.analytic_smooth cell.analytic_compact
      cell.analytic_support cell.next_subset cell.analytic_plateau
      cell.readinessCutoff cell.readiness_smooth cell.readiness_compact
      cell.readiness_support
  exact ⟨
    { domain := cell.nextDomain
      domain_open := cell.next_open
      core_subset := cell.core_subset
      domain_subset := cell.next_subset.trans state.domain_subset
      coefficient := VariableEllipticCutoffSource.coefficient
        cell.readinessCutoff a
      data := nextData }⟩

/-- Construct the successor and retain an open neighborhood of the fixed
core on which its localized coefficient is exactly the current coefficient.
This is the coefficient-domain invariant required to feed the result into a
subsequent diagonal stage. -/
theorem ShrinkingReadyLookahead.successorPlateau_nonempty
    {n s : ℕ} {U initialDomain core : Set Plane} {w : Fin 2 → Plane}
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData ((s + 1) + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (initialPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j)
    {reference : Fin 2 → Fin 2 → Plane → ℝ}
    (state : ShrinkingReadyPlateau s w core initialDomain reference
      (step.succ volume w)) :
    Nonempty (ShrinkingReadyPlateau (s + 1) w core initialDomain a
      (step.succ volume w)) := by
  obtain ⟨cell⟩ := ShrinkingLookaheadCell.nonempty s w a has
    core_compact state.lookahead.domain_open state.lookahead.core_subset
      κ κ_pos (fun y hy ↦ elliptic_on y
        (state.lookahead.domain_subset hy))
  obtain ⟨nextData⟩ :=
    ForwardSuccessorReadyLookahead.successorOn_nonempty
      a level step cycles hac has
      (fun x hx ↦ initialPlateau x
        (state.lookahead.domain_subset hx))
      cell.schedule state.lookahead.data cell.patch
      cell.analyticCutoff cell.analytic_smooth cell.analytic_compact
      cell.analytic_support cell.next_subset cell.analytic_plateau
      cell.readinessCutoff cell.readiness_smooth cell.readiness_compact
      cell.readiness_support
  let next : ShrinkingReadyLookahead (s + 1) w core initialDomain
      (step.succ volume w) :=
    { domain := cell.nextDomain
      domain_open := cell.next_open
      core_subset := cell.core_subset
      domain_subset := cell.next_subset.trans
        state.lookahead.domain_subset
      coefficient := VariableEllipticCutoffSource.coefficient
        cell.readinessCutoff a
      data := nextData }
  let O : Set Plane := interior {x | cell.readinessCutoff x = 1}
  have hcoreO : core ⊆ O := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr (cell.readiness_one x hx)
  have hOnext : O ⊆ cell.nextDomain := by
    intro x hx
    have hcut : cell.readinessCutoff x = 1 :=
      (interior_subset
        (s := {x : Plane | cell.readinessCutoff x = 1})) hx
    exact cell.readiness_support (subset_tsupport cell.readinessCutoff (by
      change cell.readinessCutoff x ≠ 0
      rw [hcut]
      norm_num))
  exact ⟨
    { lookahead := next
      plateau := O
      plateau_open := isOpen_interior
      core_subset := hcoreO
      plateau_subset := hOnext
      coefficient_eq := by
        intro i j x hx
        have hcut : cell.readinessCutoff x = 1 :=
          (interior_subset
            (s := {x : Plane | cell.readinessCutoff x = 1})) hx
        simp only [next, VariableEllipticCutoffSource.coefficient,
          hcut, one_mul]
      coefficient_compact :=
        VariableEllipticCutoffSource.coefficient_hasCompactSupport a
          cell.readiness_compact
      coefficient_smooth :=
        VariableEllipticCutoffSource.coefficient_contDiff a
          cell.readiness_smooth has }⟩

/-- Arbitrary finite look-ahead construction with genuinely decreasing open
domains around one fixed compact core. -/
theorem shrinkingReadyLookahead_nonempty
    {n : ℕ} (m : ℕ) {U initialDomain core : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (initialPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core)
    (initial_open : IsOpen initialDomain)
    (core_subset : core ⊆ initialDomain)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    Nonempty (ShrinkingReadyLookahead m w core initialDomain
      (step.succ volume w)) := by
  induction m with
  | zero =>
      exact shrinkingReadyLookaheadZero_nonempty
        w a level step cycles (by omega) hac has initialPlateau
          core_compact initial_open core_subset
  | succ m ih =>
      let shallow : ∀ word : DirectionWord n,
          LoadReadyCycleData (m + 1) w a (level.state word) :=
        fun word ↦ (cycles word).mono (by omega)
      obtain ⟨state⟩ := ih shallow
      exact state.successor_nonempty a level step cycles hac has
        initialPlateau core_compact κ κ_pos elliptic_on

/-- Arbitrary finite shrinking look-ahead with the final coefficient plateau
retained.  Unlike `shrinkingReadyLookahead_nonempty`, this result can be
iterated: it exposes a smaller open neighborhood of the fixed core on which
the new compactly supported coefficient agrees with the previous one. -/
theorem shrinkingReadyPlateau_nonempty
    {n : ℕ} (m : ℕ) {U initialDomain core : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (m + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (initialPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core)
    (initial_open : IsOpen initialDomain)
    (core_subset : core ⊆ initialDomain)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    Nonempty (ShrinkingReadyPlateau m w core initialDomain a
      (step.succ volume w)) := by
  induction m with
  | zero =>
      exact shrinkingReadyPlateauZero_nonempty
        w a level step cycles (by omega) hac has initialPlateau
          core_compact initial_open core_subset
  | succ m ih =>
      let shallow : ∀ word : DirectionWord n,
          LoadReadyCycleData (m + 1) w a (level.state word) :=
        fun word ↦ (cycles word).mono (by omega)
      obtain ⟨state⟩ := ih shallow
      exact ShrinkingReadyLookahead.successorPlateau_nonempty
        a level step cycles hac has initialPlateau core_compact
          κ κ_pos elliptic_on state

/-- Diagonal gain beyond an already available finite readiness budget.  A
depth-`s+1` root family constructs a shrinking look-ahead chain of length
`s`; the genuine depth-zero terminal equations then construct one additional
analytic step.  Folding that extended chain back over each original parent
produces an absolute gradient tower of depth `s+2`.

The conclusion is deliberately one order deeper than the input readiness.
No `LoadReady (s+2)` premise is used: this is the forward half of the
noncircular outer induction for a smooth physical root. -/
theorem exists_nextDepthGradientBridgesOfLoadReady
    {n s : ℕ} {U initialDomain core : Set Plane}
    (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (initialPlateau : ∀ x ∈ initialDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (core_compact : IsCompact core)
    (initial_open : IsOpen initialDomain)
    (core_subset : core ⊆ initialDomain)
    (κ : ℝ) (κ_pos : 0 < κ)
    (elliptic_on : ∀ y ∈ initialDomain, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j y * ξ j) :
    ∃ nextDomain : Set Plane,
      IsOpen nextDomain ∧ core ⊆ nextDomain ∧
      nextDomain ⊆ initialDomain ∧
      Nonempty (∀ word : DirectionWord n,
        { data : FiniteGradientLevelData (s + 2) w
            (level.state word) nextDomain //
          ∀ j directions, directions.length ≤ 2 →
            Set.EqOn (data.jetData.jet j directions)
              (finiteGradientExtension w (cycles word).cycle.gradientJet
                (oneDirectionChildLevel w step word) j directions)
              nextDomain }) := by
  obtain ⟨lookahead⟩ := shrinkingReadyLookahead_nonempty
    s w a level step cycles hac has initialPlateau
      core_compact initial_open core_subset κ κ_pos elliptic_on
  obtain ⟨cell⟩ := ShrinkingLookaheadCell.nonempty
    s w a has core_compact lookahead.domain_open lookahead.core_subset
      κ κ_pos (fun y hy ↦ elliptic_on y (lookahead.domain_subset hy))
  obtain ⟨extension⟩ := terminalExtensionOn_nonempty_ofForwardChain
    a level step cycles hac has
      (fun x hx ↦ initialPlateau x (lookahead.domain_subset hx))
      lookahead.data.chain cell.schedule cell.patch
      cell.analyticCutoff cell.analytic_smooth cell.analytic_compact
      cell.analytic_support cell.next_subset cell.analytic_plateau
  let extended := extension.extendedChain
  refine ⟨cell.nextDomain, cell.next_open, cell.core_subset,
    cell.next_subset.trans lookahead.domain_subset, ?_⟩
  refine ⟨?_⟩
  intro word
  have hplateau : ∀ x ∈ cell.nextDomain,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ initialPlateau x
      (lookahead.domain_subset (cell.next_subset hx))
  let bridge := absoluteGradientBridgeOfForwardStepChain
    level step word (cycles word).cycle
      (cycles word).directions_eq_nil hplateau extended
  have hdepth : (s + 1) + 1 = s + 2 := by omega
  rw [hdepth] at bridge
  exact bridge

/-- Construct an arbitrary finite look-ahead chain from one explicit nested
build schedule.  This replaces the former depth-one, depth-two, and
depth-three constructors by a single induction. -/
theorem ForwardLookaheadBuildSchedule.lookahead_nonempty
    {n s : ℕ} {U Ueq : Set Plane} {w : Fin 2 → Plane}
    {a : Fin 2 → Fin 2 → Plane → ℝ}
    {schedule : ForwardCoefficientCutoffSchedule w Ueq a s}
    (build : ForwardLookaheadBuildSchedule w Ueq a schedule)
    (level : Level volume w n)
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData (s + 1) w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (ForwardSuccessorReadyLookahead s w Ueq
      schedule.firstCoefficient (step.succ volume w)) := by
  induction build with
  | zero χ hχ hχc hχU =>
      exact ⟨forwardSuccessorReadyLookaheadZeroOfLoadReady
        w a level step cycles (by omega) hac has hplateau
          χ hχ hχc hχU⟩
  | @succ s schedule previous patch ψ hψ hψc hψV hψPlateau
      χ hχ hχc hχU ih =>
      let shallow : ∀ word : DirectionWord n,
          LoadReadyCycleData (s + 1) w a (level.state word) :=
        fun word ↦ (cycles word).mono (by omega)
      obtain ⟨data⟩ := ih shallow
      let extended := ForwardSuccessorReadyLookahead.successor_nonempty
        a level step cycles hac has hplateau schedule data patch
          ψ hψ hψc hψV hψPlateau
      rw [schedule.firstCoefficient_snoc χ hχ hχc hχU]
      exact extended

/-- Construct one coherent global look-ahead step from the flattened
successor equations on the complete level `n + 1`. -/
theorem exists_globalSecondStep_for_loadReadyResetSource
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V) :
    ∃ nextStep : Level.Step volume w (step.succ volume w) nextPatch.V,
      nextStep.cutoff = ψ :=
  exists_step_with_cutoff w
    (VariableEllipticCutoffSource.coefficient χ a)
    (step.succ volume w) nextPatch
    (successorCyclesOfSecondReadyResetSource
      w a level step (fun word ↦ (cycles word).toSecondReady hm)
        hac has hplateau χ hχ hχc hχU)
    ψ hψ hψc hψV

/-- Coherent complete family transition retaining the common look-ahead
step itself.  The returned step is ready to become the analytic input of the
next recursion cell. -/
theorem exists_globalSecondStep_and_successorSecondReadyCyclesOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    Nonempty (Σ _nextStep :
        { nextStep : Level.Step volume w (step.succ volume w) nextPatch.V //
          nextStep.cutoff = ψ },
      ∀ child : DirectionWord (n + 1),
        SecondReadyCycleData w
          (VariableEllipticCutoffSource.coefficient ζ a)
          ((step.succ volume w).state child)) := by
  obtain ⟨nextStep, hnextCutoff⟩ :=
    exists_globalSecondStep_for_loadReadyResetSource
      w a level step cycles (by omega) hac has hplateau
        χ hχ hχc hχU nextPatch ψ hψ hψc hψV
  exact ⟨⟨⟨nextStep, hnextCutoff⟩,
    successorSecondReadyCyclesOfGlobalSecondStepOn
      w a level step cycles hm hac has hplateau nextStep hVU hVpatch
        (fun x hx ↦ by simpa [hnextCutoff] using hψone x hx)
        ζ hζ hζc hζV⟩⟩

/-- The first scheduled look-ahead cell as an actual chain.  Its sole step is
constructed from the retained successor equations, and the prescribed inner
cutoff proves the plateau field stored by `GlobalPlateauStepChain`. -/
theorem exists_globalPlateauStepChain_one_for_loadReadyResetSource
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 1 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ nextStep :
        { nextStep : Level.Step volume w (step.succ volume w) nextPatch.V //
          nextStep.cutoff = ψ },
      GlobalPlateauStepChain w V (n := n) (r := 1)
        (step.succ volume w) 1 (nextStep.1.succ volume w)) := by
  obtain ⟨nextStep, hnextCutoff⟩ :=
    exists_globalSecondStep_for_loadReadyResetSource
      w a level step cycles hm hac has hplateau
        χ hχ hχc hχU nextPatch ψ hψ hψc hψV
  let hnextPlateau : ∀ x ∈ V,
      nextStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ by simpa [hnextCutoff] using hψone x hx
  exact ⟨⟨⟨nextStep, hnextCutoff⟩,
    GlobalPlateauStepChain.succ GlobalPlateauStepChain.nil
      nextStep hnextPlateau⟩⟩

/-- First diagonal recursion cell.  Besides the genuine one-step chain it
retains equations on that chain's top level.  Those equations are built from
the same global step and are therefore the exact analytic input for the next
look-ahead construction. -/
theorem exists_globalPlateauStepChain_one_and_topCyclesOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V)
    (θ : Plane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V) :
    Nonempty (Σ nextStep :
        { nextStep : Level.Step volume w (step.succ volume w) nextPatch.V //
          nextStep.cutoff = ψ },
      (GlobalPlateauStepChain w V (n := n) (r := 1)
          (step.succ volume w) 1 (nextStep.1.succ volume w)) ×
      (∀ topWord : DirectionWord ((n + 1) + 1),
        ParentCycleData w
          (VariableEllipticCutoffSource.coefficient θ
            (VariableEllipticCutoffSource.coefficient ζ a))
          ((nextStep.1.succ volume w).state topWord))) := by
  rcases exists_globalSecondStep_and_successorSecondReadyCyclesOfLoadReady
    w a level step cycles hm hac has hplateau χ hχ hχc hχU
      nextPatch ψ hψ hψc hψV hVU hVpatch hψone ζ hζ hζc hζV with
      ⟨nextStep, children⟩
  let hnextPlateau : ∀ x ∈ V,
      nextStep.1.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ by simpa [nextStep.2] using hψone x hx
  let chain : GlobalPlateauStepChain w V (n := n) (r := 1)
      (step.succ volume w) 1 (nextStep.1.succ volume w) :=
    GlobalPlateauStepChain.succ GlobalPlateauStepChain.nil
      nextStep.1 hnextPlateau
  let topCycles := successorCyclesOfSecondReadyResetSource
    w (VariableEllipticCutoffSource.coefficient ζ a)
      (step.succ volume w) nextStep.1 children
      (VariableEllipticCutoffSource.coefficient_hasCompactSupport a hζc)
      (VariableEllipticCutoffSource.coefficient_contDiff a hζ has)
      hnextPlateau θ hθ hθc hθV
  exact ⟨⟨nextStep, chain, topCycles⟩⟩

/-- Construct a genuine two-step look-ahead chain.  The second ambient step
is obtained by applying the elliptic theorem to the exact top equations
returned by the first diagonal cell. -/
theorem exists_globalPlateauStepChain_two_for_loadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V)
    (θ : Plane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V)
    (topPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient θ
        (VariableEllipticCutoffSource.coefficient ζ a)))
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρtop : tsupport ρ ⊆ topPatch.V)
    (hρone : ∀ x ∈ V, ρ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ top : Level volume w (n + (1 + 2)),
      GlobalPlateauStepChain w V (n := n) (r := 1)
        (step.succ volume w) 2 top) := by
  rcases exists_globalPlateauStepChain_one_and_topCyclesOfLoadReady
    w a level step cycles hm hac has hplateau χ hχ hχc hχU
      nextPatch ψ hψ hψc hψV hVU hVpatch hψone
      ζ hζ hζc hζV θ hθ hθc hθV with
      ⟨nextStep, chain, topCycles⟩
  obtain ⟨topStep, htopCutoff⟩ := exists_step_with_cutoff w
    (VariableEllipticCutoffSource.coefficient θ
      (VariableEllipticCutoffSource.coefficient ζ a))
    (nextStep.1.succ volume w) topPatch topCycles
      ρ hρ hρc hρtop
  let htopPlateau : ∀ x ∈ V,
      topStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ by simpa [htopCutoff] using hρone x hx
  exact ⟨⟨topStep.succ volume w,
    GlobalPlateauStepChain.succ chain topStep htopPlateau⟩⟩

/-- Strengthened two-step diagonal invariant.  For a depth-three input it
retains both concrete look-ahead steps, their coherent chain, and the genuine
depth-two family on the first successor level reconstructed from that same
chain.  This is the exact state needed to construct a third step. -/
theorem exists_globalPlateauStepChain_two_and_successorLoadReadyTwo
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData 3 w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V)
    (θ : Plane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V)
    (topPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient θ
        (VariableEllipticCutoffSource.coefficient ζ a)))
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρtop : tsupport ρ ⊆ topPatch.V)
    (hρone : ∀ x ∈ V, ρ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ nextStep :
        { nextStep : Level.Step volume w (step.succ volume w) nextPatch.V //
          nextStep.cutoff = ψ },
      Σ topStep :
        { topStep : Level.Step volume w
            (nextStep.1.succ volume w) topPatch.V //
          topStep.cutoff = ρ },
        (GlobalPlateauStepChain w V (n := n) (r := 1)
            (step.succ volume w) 2 (topStep.1.succ volume w)) ×
        (∀ child : DirectionWord (n + 1),
          LoadReadyCycleData 2 w
            (VariableEllipticCutoffSource.coefficient ζ a)
            ((step.succ volume w).state child))) := by
  rcases exists_globalPlateauStepChain_one_and_topCyclesOfLoadReady
    w a level step cycles (by omega) hac has hplateau χ hχ hχc hχU
      nextPatch ψ hψ hψc hψV hVU hVpatch hψone
      ζ hζ hζc hζV θ hθ hθc hθV with
      ⟨nextStep, chain, topCycles⟩
  obtain ⟨topStep, htopCutoff⟩ := exists_step_with_cutoff w
    (VariableEllipticCutoffSource.coefficient θ
      (VariableEllipticCutoffSource.coefficient ζ a))
    (nextStep.1.succ volume w) topPatch topCycles
      ρ hρ hρc hρtop
  let htopPlateau : ∀ x ∈ V,
      topStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ by simpa [htopCutoff] using hρone x hx
  let chainTwo : GlobalPlateauStepChain w V (n := n) (r := 1)
      (step.succ volume w) 2 (topStep.succ volume w) :=
    GlobalPlateauStepChain.succ chain topStep htopPlateau
  let children := successorLoadReadyCyclesOfGlobalStepChain
    a level step cycles (m := 2) (by omega) hac has
      (fun x hx ↦ hplateau x (hVU hx)) chainTwo
      ζ hζ hζc hζV
  exact ⟨⟨nextStep, ⟨topStep, htopCutoff⟩, chainTwo, children⟩⟩

/-- Extend the diagonal invariant to three genuine look-ahead steps.  The
depth-two successor family retained above is upgraded with the second stored
step, flattened into equations on the next level, and used to construct the
third ambient elliptic step. -/
theorem exists_globalPlateauStepChain_three_for_loadReady
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData 4 w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V)
    (θ : Plane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V)
    (topPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient θ
        (VariableEllipticCutoffSource.coefficient ζ a)))
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρtop : tsupport ρ ⊆ topPatch.V)
    (hVtop : V ⊆ topPatch.V)
    (hρone : ∀ x ∈ V, ρ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (middleCutoff : Plane → ℝ)
    (hmiddle : ContDiff ℝ ∞ middleCutoff)
    (hmiddlec : HasCompactSupport middleCutoff)
    (hmiddleV : tsupport middleCutoff ⊆ V)
    (μ : Plane → ℝ) (hμ : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) (hμV : tsupport μ ⊆ V)
    (thirdPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient μ
        (VariableEllipticCutoffSource.coefficient middleCutoff
          (VariableEllipticCutoffSource.coefficient ζ a))))
    (σ : Plane → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hσc : HasCompactSupport σ)
    (hσthird : tsupport σ ⊆ thirdPatch.V)
    (hσone : ∀ x ∈ V, σ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (SuccessorReadyLookahead 3 w V
      (VariableEllipticCutoffSource.coefficient ζ a)
      (step.succ volume w)) := by
  let cyclesThree : ∀ word : DirectionWord n,
      LoadReadyCycleData 3 w a (level.state word) :=
    fun word ↦ (cycles word).mono (by omega)
  rcases exists_globalPlateauStepChain_two_and_successorLoadReadyTwo
    w a level step cyclesThree hac has hplateau χ hχ hχc hχU
      nextPatch ψ hψ hψc hψV hVU hVpatch hψone
      ζ hζ hζc hζV θ hθ hθc hθV topPatch
      ρ hρ hρc hρtop hρone with
      ⟨nextStep, topStep, chainTwo, childrenReady⟩
  let hnextPlateau : ∀ x ∈ V,
      nextStep.1.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ by simpa [nextStep.2] using hψone x hx
  let htopPlateau : ∀ x ∈ V,
      topStep.1.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ by simpa [topStep.2] using hρone x hx
  let grandchildren := successorSecondReadyCyclesOfGlobalSecondStepOn
    w (VariableEllipticCutoffSource.coefficient ζ a)
      (step.succ volume w) nextStep.1 childrenReady (by omega)
      (VariableEllipticCutoffSource.coefficient_hasCompactSupport a hζc)
      (VariableEllipticCutoffSource.coefficient_contDiff a hζ has)
      hnextPlateau topStep.1 (Set.Subset.rfl) hVtop htopPlateau
      middleCutoff hmiddle hmiddlec hmiddleV
  let terminalCycles := successorCyclesOfSecondReadyResetSource
    w (VariableEllipticCutoffSource.coefficient middleCutoff
        (VariableEllipticCutoffSource.coefficient ζ a))
      (nextStep.1.succ volume w) topStep.1 grandchildren
      (VariableEllipticCutoffSource.coefficient_hasCompactSupport
        (VariableEllipticCutoffSource.coefficient ζ a) hmiddlec)
      (VariableEllipticCutoffSource.coefficient_contDiff
        (VariableEllipticCutoffSource.coefficient ζ a) hmiddle
        (VariableEllipticCutoffSource.coefficient_contDiff a hζ has))
      htopPlateau μ hμ hμc hμV
  obtain ⟨thirdStep, hthirdCutoff⟩ := exists_step_with_cutoff w
    (VariableEllipticCutoffSource.coefficient μ
      (VariableEllipticCutoffSource.coefficient middleCutoff
        (VariableEllipticCutoffSource.coefficient ζ a)))
    (topStep.1.succ volume w) thirdPatch terminalCycles
      σ hσ hσc hσthird
  let hthirdPlateau : ∀ x ∈ V,
      thirdStep.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
    fun x hx ↦ by simpa [hthirdCutoff] using hσone x hx
  let chainThree : GlobalPlateauStepChain w V (n := n) (r := 1)
      (step.succ volume w) 3 (thirdStep.succ volume w) :=
    GlobalPlateauStepChain.succ chainTwo thirdStep hthirdPlateau
  exact ⟨SuccessorReadyLookahead.ofGlobalChain
    a level step cycles (m := 3) (by omega) hac has
      (fun x hx ↦ hplateau x (hVU hx)) chainThree
      ζ hζ hζc hζV⟩

/-- First nontrivial scheduled arbitrary-depth transition: the preceding
two-step constructor supplies the complete absolute bridges needed to turn a
depth-three reset family into a depth-two successor family. -/
theorem exists_successorLoadReadyCycles_three_to_two_of_schedule
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData 3 w a (level.state word))
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V)
    (θ : Plane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V)
    (topPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient θ
        (VariableEllipticCutoffSource.coefficient ζ a)))
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρtop : tsupport ρ ⊆ topPatch.V)
    (hρone : ∀ x ∈ V, ρ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (finalCutoff : Plane → ℝ) (hfinal : ContDiff ℝ ∞ finalCutoff)
    (hfinalc : HasCompactSupport finalCutoff)
    (hfinalV : tsupport finalCutoff ⊆ V) :
    Nonempty (∀ child : DirectionWord (n + 1),
      LoadReadyCycleData 2 w
        (VariableEllipticCutoffSource.coefficient finalCutoff a)
        ((step.succ volume w).state child)) := by
  rcases exists_globalPlateauStepChain_two_for_loadReady
    w a level step cycles (by omega) hac has hplateau
      χ hχ hχc hχU nextPatch ψ hψ hψc hψV hVU hVpatch hψone
      ζ hζ hζc hζV θ hθ hθc hθV topPatch
      ρ hρ hρc hρtop hρone with
      ⟨_top, chain⟩
  exact ⟨successorLoadReadyCyclesOfGlobalStepChain
    a level step cycles (by omega) hac has
      (fun x hx ↦ hplateau x (hVU hx)) chain
      finalCutoff hfinal hfinalc hfinalV⟩

/-- Projection of the coherent family transition when the common look-ahead
step need not be exposed to the caller. -/
theorem exists_successorSecondReadyCyclesOfLoadReadyGlobal
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) {U Ueq V : Set Plane}
    (step : Level.Step volume w level U)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hplateau : ∀ x ∈ Ueq,
      step.cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (nextPatch : PatchData w
      (VariableEllipticCutoffSource.coefficient χ a))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ nextPatch.V)
    (hVU : V ⊆ Ueq) (hVpatch : V ⊆ nextPatch.V)
    (hψone : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ζ : Plane → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ V) :
    Nonempty (∀ child : DirectionWord (n + 1),
      SecondReadyCycleData w
        (VariableEllipticCutoffSource.coefficient ζ a)
        ((step.succ volume w).state child)) := by
  rcases exists_globalSecondStep_and_successorSecondReadyCyclesOfLoadReady
    w a level step cycles hm hac has hplateau χ hχ hχc hχU
      nextPatch ψ hψ hψc hψV hVU hVpatch hψone ζ hζ hζc hζV with
      ⟨_nextStep, children⟩
  exact ⟨children⟩

/-- One complete finite induction stage with provenance retained: run the
analytic gain for every parent, retain the chosen plateau cutoff, and keep
the exact local equation and first source jet of every child. -/
theorem exists_step_and_successorLocalEquationFirstJetsOfSecondReady
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (level.state word))
    {Ueq : Set Plane}
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w level patch.V //
        step.cutoff = ψ },
      ∀ child : DirectionWord (n + 1),
        LocalEquationFirstJet w a
          (((step.1).succ volume w).state child) Ueq) := by
  obtain ⟨step, hcutoff⟩ := exists_step_with_cutoff
    w a level patch (fun word ↦ (cycles word).cycle)
      ψ hψ hψc hψV
  have hchildren := successorLocalEquationFirstJetsOfSecondReadyResetSource
    w a level step cycles patch.a_compact patch.a_smooth
      (fun x hx ↦ by simpa [hcutoff] using hψone x hx)
  exact ⟨⟨⟨step, hcutoff⟩, hchildren⟩⟩

/-- A depth-two load-ready family runs one complete analytic stage while
retaining both the exact child equations and the load packages required to
differentiate those equations once more. -/
theorem exists_step_and_successorLocalEquationWithLoadDataOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 2 ≤ m) {Ueq : Set Plane}
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w level patch.V //
        step.cutoff = ψ },
      ∀ child : DirectionWord (n + 1),
        LocalEquationFirstJet.WithLoadData w a
          (((step.1).succ volume w).state child) Ueq) := by
  obtain ⟨step, hcutoff⟩ := exists_step_with_cutoff
    w a level patch (fun word ↦ (cycles word).cycle)
      ψ hψ hψc hψV
  have hchildren :=
    successorLocalEquationWithLoadDataOfLoadReadyResetSource
      w a level step cycles hm patch.a_compact patch.a_smooth
        (fun x hx ↦ by simpa [hcutoff] using hψone x hx)
  exact ⟨⟨⟨step, hcutoff⟩, hchildren⟩⟩

/-- Base recursion cell: advance the absolute bridge from a second-ready
equation family and retain the exact first source jet of every child created
by that same analytic step. -/
theorem exists_succGradientBridge_and_successorLocalEquationFirstJets
    {n : ℕ} {Ueq : Set Plane} (w : Fin 2 → Plane)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    {baseState : GlobalWeakH2State volume w}
    (bridge : { data : FiniteGradientLevelData n w baseState Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (targetJet j directions) Ueq })
    (hn : 1 ≤ n)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (bridge.1.level.state word))
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w bridge.1.level patch.V //
        step.cutoff = ψ },
      ({ next : { data : FiniteGradientLevelData (n + 1) w baseState Ueq //
          ∀ j directions, directions.length ≤ 2 →
            Set.EqOn (data.jetData.jet j directions)
              (targetJet j directions) Ueq } //
        next.1.level = step.1.succ volume w }) ×
      (∀ child : DirectionWord (n + 1),
        LocalEquationFirstJet w a
          ((step.1.succ volume w).state child) Ueq)) := by
  rcases exists_step_and_successorLocalEquationFirstJetsOfSecondReady
    w a bridge.1.level patch cycles ψ hψ hψc hψV hψone with
      ⟨step, children⟩
  let next := FiniteGradientLevelData.succPreservingEqOnTwoOfPositive
    targetJet bridge hn step.1
      (fun x hx ↦ by simpa [step.2] using hψone x hx)
  exact ⟨⟨step, ⟨⟨next, rfl⟩, children⟩⟩⟩

/-- Advance a genuine absolute bridge and retain the complete load-carrying
equation family created by the same analytic step.  This is the recursion
cell with both outputs needed by the following stage: geometric jet data and
source provenance. -/
theorem exists_succGradientBridge_and_successorLocalEquationWithLoadData
    {n r : ℕ} {Ueq : Set Plane} (w : Fin 2 → Plane)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    {baseState : GlobalWeakH2State volume w}
    (bridge : { data : FiniteGradientLevelData n w baseState Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (targetJet j directions) Ueq })
    (hn : 1 ≤ n)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData r w a (bridge.1.level.state word))
    (hr : 2 ≤ r)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) :
    Nonempty (Σ step : { step : Level.Step volume w bridge.1.level patch.V //
        step.cutoff = ψ },
      ({ next : { data : FiniteGradientLevelData (n + 1) w baseState Ueq //
          ∀ j directions, directions.length ≤ 2 →
            Set.EqOn (data.jetData.jet j directions)
              (targetJet j directions) Ueq } //
        next.1.level = step.1.succ volume w }) ×
      (∀ child : DirectionWord (n + 1),
        LocalEquationFirstJet.WithLoadData w a
          ((step.1.succ volume w).state child) Ueq)) := by
  rcases exists_step_and_successorLocalEquationWithLoadDataOfLoadReady
    w a bridge.1.level patch cycles hr ψ hψ hψc hψV hψone with
      ⟨step, children⟩
  let next := FiniteGradientLevelData.succPreservingEqOnTwoOfPositive
    targetJet bridge hn step.1
      (fun x hx ↦ by simpa [step.2] using hψone x hx)
  exact ⟨⟨step, ⟨⟨next, rfl⟩, children⟩⟩⟩

/-- Flatten the retained output of the bridge recursion cell through a fresh
coefficient cutoff.  The result is a genuine equation family on exactly the
new bridge level and can therefore feed the next analytic cell. -/
theorem exists_succGradientBridge_and_successorCyclesOfLoadReady
    {n r : ℕ} {Ueq : Set Plane} (w : Fin 2 → Plane)
    (targetJet : Fin 2 → List (Fin 2) → Plane → ℝ)
    {baseState : GlobalWeakH2State volume w}
    (bridge : { data : FiniteGradientLevelData n w baseState Ueq //
      ∀ j directions, directions.length ≤ 2 →
        Set.EqOn (data.jetData.jet j directions)
          (targetJet j directions) Ueq })
    (hn : 1 ≤ n)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData r w a (bridge.1.level.state word))
    (hr : 2 ≤ r)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    Nonempty (Σ step : { step : Level.Step volume w bridge.1.level patch.V //
        step.cutoff = ψ },
      ({ next : { data : FiniteGradientLevelData (n + 1) w baseState Ueq //
          ∀ j directions, directions.length ≤ 2 →
            Set.EqOn (data.jetData.jet j directions)
              (targetJet j directions) Ueq } //
        next.1.level = step.1.succ volume w }) ×
      (∀ child : DirectionWord (n + 1),
        ParentCycleData w
          (VariableEllipticCutoffSource.coefficient χ a)
          ((step.1.succ volume w).state child))) := by
  rcases exists_succGradientBridge_and_successorLocalEquationWithLoadData
    w targetJet bridge hn a patch cycles hr ψ hψ hψc hψV hψone with
      ⟨step, next, children⟩
  exact ⟨⟨step, next, fun child ↦
    (children child).seed.toParent χ hχ hχc hχU
      patch.a_compact patch.a_smooth⟩⟩

/-- Flatten the provenance-retaining stage through the chosen coefficient
cutoff when the ordinary parent-cycle interface is required. -/
theorem exists_step_and_successorCyclesOfSecondReady
    {n : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      SecondReadyCycleData w a (level.state word))
    {Ueq : Set Plane}
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    Nonempty (Σ step : { step : Level.Step volume w level patch.V //
        step.cutoff = ψ },
      ∀ child : DirectionWord (n + 1),
        ParentCycleData w
          (VariableEllipticCutoffSource.coefficient χ a)
          (((step.1).succ volume w).state child)) := by
  rcases exists_step_and_successorLocalEquationFirstJetsOfSecondReady
    w a level patch cycles ψ hψ hψc hψV hψone with
      ⟨step, hchildren⟩
  exact ⟨⟨step, fun child ↦
    (hchildren child).toParent χ hχ hχc hχU
      patch.a_compact patch.a_smooth⟩⟩

/-- A finite-ready family of any positive depth can run one complete
successor stage.  Only one layer is consumed by this interface; excess depth
remains explicit in the input and may be organized by the outer finite
induction. -/
theorem exists_step_and_successorCyclesOfLoadReady
    {n m : ℕ} (w : Fin 2 → Plane)
    (a : Fin 2 → Fin 2 → Plane → ℝ)
    (level : Level volume w n) (patch : PatchData w a)
    (cycles : ∀ word : DirectionWord n,
      LoadReadyCycleData m w a (level.state word))
    (hm : 1 ≤ m) {Ueq : Set Plane}
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    (hψone : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq) :
    Nonempty (Σ step : { step : Level.Step volume w level patch.V //
        step.cutoff = ψ },
      ∀ child : DirectionWord (n + 1),
        ParentCycleData w
          (VariableEllipticCutoffSource.coefficient χ a)
          (((step.1).succ volume w).state child)) := by
  exact exists_step_and_successorCyclesOfSecondReady
    w a level patch (fun word ↦ (cycles word).toSecondReady hm)
      ψ hψ hψc hψV hψone χ hχ hχc hχU

end SteklovLean.VariableEllipticWeakJetLevelAssembly

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.finiteLoadExtension_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.finiteLoadExtension_self

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.relativeStepOfSuccessorStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.relativeStepOfSuccessorStep

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantLevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantStep

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantStep_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantStep_succ

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantLevel_one_eq_oneDirectionChildLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.descendantLevel_one_eq_oneDirectionChildLevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.relevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.relevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succAlongGlobalDescendant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succAlongGlobalDescendant

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succAlongGlobalDescendantPreservingEqOnTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succAlongGlobalDescendantPreservingEqOnTwo

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.GlobalPlateauStepChain.advanceDescendantBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.GlobalPlateauStepChain.advanceDescendantBridge

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.GlobalPlateauStepChain.unsnoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.GlobalPlateauStepChain.unsnoc

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.toLoadReadyZeroOfDirectionsEqNil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.toLoadReadyZeroOfDirectionsEqNil

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgeOfGlobalStepChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgeOfGlobalStepChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgesOfGlobalStepChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgesOfGlobalStepChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCyclesOfGlobalStepChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCyclesOfGlobalStepChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.SuccessorReadyLookahead.ofGlobalChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.SuccessorReadyLookahead.ofGlobalChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.SuccessorReadyLookahead.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.SuccessorReadyLookahead.snoc

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.SuccessorReadyLookahead.prefixOfSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.SuccessorReadyLookahead.prefixOfSucc

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteLoadJetData.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteLoadJetData.restrict

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.localThirdColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.localThirdColumns

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.restrict

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.rebaseAtOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.rebaseAtOne

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.rebaseAtOneOfEqOnTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.rebaseAtOneOfEqOnTwo

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.rebaseAtSuffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.rebaseAtSuffix

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succ_jet_eq_of_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succ_jet_eq_of_length_le

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succPreservingEqOnTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succPreservingEqOnTwo

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succPreservingEqOnTwoOfPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succPreservingEqOnTwoOfPositive

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.restrict

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LoadReadyCycleData.toFiniteLoadJetData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LoadReadyCycleData.toFiniteLoadJetData

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.replaceValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.replaceValue

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LoadReadyCycleData.replaceValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LoadReadyCycleData.replaceValue

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofBaseEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofBaseEquation

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofBaseEquationFiniteReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofBaseEquationFiniteReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquation

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedSourceExpression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedSourceExpression

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedSourceExpressionLocalLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedSourceExpressionLocalLoad

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquationLocalDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquationLocalDerivative

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toParent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toParent

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.restrict

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.differentiatedEquationOnChildAE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.differentiatedEquationOnChildAE

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReadyUsing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReadyUsing

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReadyOfFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReadyOfFiniteJet

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReadyOfFiniteJetData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toSecondReadyOfFiniteJetData

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.finiteSourceJetUsing_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.finiteSourceJetUsing_weak

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toLoadReadyOfFiniteJetData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.toLoadReadyOfFiniteJetData

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.toSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.toSecondReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.restrict

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.toSecondReadyOfGradientPackages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.toSecondReadyOfGradientPackages

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.familyToSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.WithLoadData.familyToSecondReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_atoms

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_using_of_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_using_of_atoms

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.freshFiniteJet_sourceData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.freshFiniteJet_sourceData

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.freshFiniteJet_sourceData_of_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.freshFiniteJet_sourceData_of_level

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.oneDirectionChildLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.oneDirectionChildLevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.oneDirectionChildLevel_gradient_eqOn_of_directions_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.oneDirectionChildLevel_gradient_eqOn_of_directions_eq_nil

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.oneDirectionFiniteGradientLevelData_of_directions_eq_nil

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.childGradientJetDataOfAbsoluteBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.childGradientJetDataOfAbsoluteBridge

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_topOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_topOrder

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_currentLoad_topGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_currentLoad_topGradient

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.gradientAtom_hasWeakLineDerivAtOnLocallyL2_of_state_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.gradientAtom_hasWeakLineDerivAtOnLocallyL2_of_state_eqOn

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_topStates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_topStates

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.nextSource_hasWeakLineDerivAtOnLocallyL2_of_level

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.differentiatedEquationOnChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.differentiatedEquationOnChild

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_with_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_with_cutoff

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.childGradientJetDataOfStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.childGradientJetDataOfStep

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorEquationOnPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorEquationOnPlateau

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJet

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfLocalSourceDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfLocalSourceDerivative

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFreshFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFreshFiniteJet

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFreshLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFreshLevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJetOfResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJetOfResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationWithLoadDataOfResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationWithLoadDataOfResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorGradientPackagesOfSecondStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorGradientPackagesOfSecondStep

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorGradientPackagesOfSecondStepOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorGradientPackagesOfSecondStepOn

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorSecondReadyCycleOfSecondStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorSecondReadyCycleOfSecondStep

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorSecondReadyCycleOfSecondStepOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorSecondReadyCycleOfSecondStepOn

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorSecondReadyCyclesOfGlobalSecondStepOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorSecondReadyCyclesOfGlobalSecondStepOn

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorRelativeCyclesOfLoadReadyResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorRelativeCyclesOfLoadReadyResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_second_step_for_loadReadyResetParent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_second_step_for_loadReadyResetParent

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorSecondReadyCycleOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorSecondReadyCycleOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorSecondReadyCyclesOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorSecondReadyCyclesOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfLoadAndLevelIdentifications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfLoadAndLevelIdentifications

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFiniteAtomExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFiniteAtomExtension

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFiniteJetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCycleOfFiniteJetExtension

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfFiniteJetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfFiniteJetExtension

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfFiniteAtomExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfFiniteAtomExtension

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfFreshLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfFreshLevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJetsOfResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJetsOfResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationWithLoadDataOfLoadReadyResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationWithLoadDataOfLoadReadyResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCycleOfAbsoluteBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCycleOfAbsoluteBridge

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCyclesOfAbsoluteBridges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCyclesOfAbsoluteBridges

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJetsOfSecondReadyResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLocalEquationFirstJetsOfSecondReadyResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.localizedFirstLoad_globalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.localizedFirstLoad_globalize

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquationLocalSecondDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquationLocalSecondDerivative

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedHarmonicEquationSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedHarmonicEquationSecondReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquationFiniteReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedEquationFiniteReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedHarmonicEquationFiniteReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedHarmonicEquationFiniteReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.succ

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.succ

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedHarmonicEquationFiniteReadyOfGradientData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ParentCycleData.ofLocalizedHarmonicEquationFiniteReadyOfGradientData

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfSecondReadyResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorCyclesOfSecondReadyResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorReadyLookaheadZeroOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorReadyLookaheadZeroOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.terminalLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.terminalLevel

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.advanceDescendantBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.advanceDescendantBridge

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgeOfForwardStepChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgeOfForwardStepChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgesOfForwardStepChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.absoluteGradientBridgesOfForwardStepChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCyclesOfForwardStepChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.successorLoadReadyCyclesOfForwardStepChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.terminalLoadReadyZeroOfForwardChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.terminalLoadReadyZeroOfForwardChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_terminalStep_ofForwardChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_terminalStep_ofForwardChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.snoc

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.TerminalExtension.extendedChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.TerminalExtension.extendedChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff_smooth

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff_compact

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCutoff_support

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCoefficient

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.snoc

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient_snoc

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCoefficient_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.firstCoefficient_snoc

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardSuccessorReadyLookahead.ofForwardChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardSuccessorReadyLookahead.ofForwardChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.forwardSuccessorReadyLookaheadZeroOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.forwardSuccessorReadyLookaheadZeroOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.terminalExtension_nonempty_ofForwardChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.terminalExtension_nonempty_ofForwardChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardSuccessorReadyLookahead.successor_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardSuccessorReadyLookahead.successor_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardLookaheadBuildSchedule.lookahead_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardLookaheadBuildSchedule.lookahead_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.quotient_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.quotient_continuous

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.exists_quotients_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.exists_quotients_sq_bound

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.exists_coefficients_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.exists_coefficients_sq_bound

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.exists_cutoff_deriv_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.exists_cutoff_deriv_sq_bound

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.ofSmoothEstimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.ofSmoothEstimates

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_ofSmoothEllipticBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_ofSmoothEllipticBuffer

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_localized_ofSmoothEllipticBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_localized_ofSmoothEllipticBuffer

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.restrict

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.terminalLevel_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.terminalLevel_restrict

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.castStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.castStep

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.castStep_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardPlateauStepChain.castStep_cutoff

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.bufferGeometry_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.bufferGeometry_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_localized_ofCompactPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_localized_ofCompactPlateau

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.terminalExtensionOn_nonempty_ofForwardChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.terminalExtensionOn_nonempty_ofForwardChain

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardSuccessorReadyLookahead.successorOn_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardSuccessorReadyLookahead.successorOn_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.repeated

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.repeat_finalCoefficient_apply_of_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.repeat_finalCoefficient_apply_of_eq_one

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient_hasCompactSupport

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ForwardCoefficientCutoffSchedule.finalCoefficient_contDiff

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ShrinkingLookaheadCell.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ShrinkingLookaheadCell.nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_ofCompactPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.PatchData.nonempty_ofCompactPlateau

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyLookaheadZero_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyLookaheadZero_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyPlateauZero_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyPlateauZero_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ShrinkingReadyLookahead.successor_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ShrinkingReadyLookahead.successor_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.ShrinkingReadyLookahead.successorPlateau_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.ShrinkingReadyLookahead.successorPlateau_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyLookahead_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyLookahead_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyPlateau_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.shrinkingReadyPlateau_nonempty

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_nextDepthGradientBridgesOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_nextDepthGradientBridgesOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalSecondStep_for_loadReadyResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalSecondStep_for_loadReadyResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalSecondStep_and_successorSecondReadyCyclesOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalSecondStep_and_successorSecondReadyCyclesOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_one_for_loadReadyResetSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_one_for_loadReadyResetSource

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_one_and_topCyclesOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_one_and_topCyclesOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_two_for_loadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_two_for_loadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_two_and_successorLoadReadyTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_two_and_successorLoadReadyTwo

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_three_for_loadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_globalPlateauStepChain_three_for_loadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorLoadReadyCycles_three_to_two_of_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorLoadReadyCycles_three_to_two_of_schedule

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorSecondReadyCyclesOfLoadReadyGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_successorSecondReadyCyclesOfLoadReadyGlobal

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorLocalEquationFirstJetsOfSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorLocalEquationFirstJetsOfSecondReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorLocalEquationWithLoadDataOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorLocalEquationWithLoadDataOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridge_and_successorLocalEquationFirstJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridge_and_successorLocalEquationFirstJets

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridge_and_successorLocalEquationWithLoadData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridge_and_successorLocalEquationWithLoadData

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridge_and_successorCyclesOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridge_and_successorCyclesOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridgeWithCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_succGradientBridgeWithCutoff

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorCyclesOfSecondReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorCyclesOfSecondReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorCyclesOfLoadReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.exists_step_and_successorCyclesOfLoadReady

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.succAE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientJetData.succAE

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.firstOfChildrenAE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.FiniteGradientLevelData.firstOfChildrenAE

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.differentiatedEquationOnChildAELocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.differentiatedEquationOnChildAELocal

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.sourceDerivative_hasWeakLineDerivAtOnLocallyL2_using_of_atoms_on

/-- info: 'SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.finiteSourceJetUsing_weak_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakJetLevelAssembly.LocalEquationFirstJet.finiteSourceJetUsing_weak_on
