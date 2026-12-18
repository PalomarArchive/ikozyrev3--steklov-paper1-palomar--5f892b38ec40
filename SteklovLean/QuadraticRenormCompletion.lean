module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.LinearMapCompletion

@[expose] public section

/-!
# Completing an equivalent quadratic seminorm

The raw vectors and their linear operations are unchanged. An equivalent
seminorm gives a canonically equivalent completion, and its parallelogram
identity supplies a genuine inner product with exactly that norm.
-/

noncomputable section

open UniformSpace Function
open scoped Topology

namespace SteklovLean.QuadraticRenormCompletion

set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  (q : Seminorm ℝ X)

/-- The original vector space with the new seminorm, before separation. -/
def Carrier (_q : Seminorm ℝ X) := X

instance : AddCommGroup (Carrier q) := inferInstanceAs (AddCommGroup X)
instance instModule : Module ℝ (Carrier q) := inferInstanceAs (Module ℝ X)
instance : SeminormedAddCommGroup (Carrier q) := q.toAddGroupSeminorm.toSeminormedAddCommGroup
instance instNormedSpace : NormedSpace ℝ (Carrier q) :=
  { instModule q with norm_smul_le c x := (map_smul_eq_mul q c x).le }

instance : IsUniformAddGroup (Carrier q) :=
  (inferInstance : SeminormedAddCommGroup (Carrier q)).to_isUniformAddGroup

instance : UniformContinuousConstSMul ℝ (Carrier q) := by
  have : IsBoundedSMul ℝ (Carrier q) := NormedSpace.toIsBoundedSMul
  infer_instance

/-- The norm on a raw representative is exactly the supplied seminorm. -/
theorem norm_carrier (x : Carrier q) : ‖x‖ = q x := rfl

/-- The separated complete space for the new seminorm. -/
abbrev Space := Completion (Carrier q)

/-- Its dense raw inclusion has exactly the prescribed norm. -/
theorem norm_coe (x : Carrier q) : ‖(x : Space q)‖ = q x :=
  Completion.norm_coe x

variable (c : ℝ) (hupper : ∀ x : X, q x ≤ ‖x‖) (hlower : ∀ x : X, ‖x‖ ≤ c * q x)

/-- The original vectors give a bounded identity in both directions. -/
def rawEquiv : Carrier q ≃L[ℝ] X := by
  let e : Carrier q ≃ₗ[ℝ] X := LinearEquiv.refl ℝ X
  exact e.toContinuousLinearEquivOfBounds (E := Carrier q) (F := X) c 1
    hlower (fun x ↦ by change q x ≤ 1 * ‖x‖; simpa only [one_mul] using hupper x)

/-- The identity on raw vectors extends to a canonical equivalence of completions. -/
def completionEquiv : Space q ≃L[ℝ] Completion X := by
  let e := rawEquiv q c hupper hlower
  let f := ContinuousLinearMap.completion (α := Carrier q) (β := X) e.toContinuousLinearMap
  let g := ContinuousLinearMap.completion (α := X) (β := Carrier q) e.symm.toContinuousLinearMap
  have hgf (x : Space q) : g (f x) = x := by
    refine Completion.induction_on x (isClosed_eq (g.continuous.comp f.continuous) continuous_id) ?_
    intro u
    dsimp only [f, g]
    simp only [ContinuousLinearMap.completion_apply_coe]
    rfl
  have hfg (x : Completion X) : f (g x) = x := by
    refine Completion.induction_on x (isClosed_eq (f.continuous.comp g.continuous) continuous_id) ?_
    intro u
    dsimp only [f, g]
    simp only [ContinuousLinearMap.completion_apply_coe]
    rfl
  exact
    { f.toLinearMap with
      invFun := g
      left_inv := hgf
      right_inv := hfg
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }

/-- The equivalence retains exactly the original raw representative. -/
theorem completionEquiv_coe (x : Carrier q) :
    completionEquiv q c hupper hlower (x : Space q) =
      (UniformSpace.Completion.toCompl (show X from x)) :=
  ContinuousLinearMap.completion_apply_coe (α := Carrier q) (β := X) _ x

/-- The inverse retains exactly the same original raw representative. -/
theorem completionEquiv_symm_coe (x : X) :
    (completionEquiv q c hupper hlower).symm (x : Completion X) =
      (UniformSpace.Completion.toCompl (show Carrier q from x)) :=
  ContinuousLinearMap.completion_apply_coe (α := X) (β := Carrier q) _ x

/-- The original norm is bounded by the same comparison constant on the whole completion. -/
theorem norm_completionEquiv_le (x : Space q) :
    ‖completionEquiv q c hupper hlower x‖ ≤ c * ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [completionEquiv_coe]
  change ‖((show X from u) : Completion X)‖ ≤ c * ‖(u : Space q)‖
  rw [Completion.norm_coe, norm_coe]
  exact hlower u

/-- The quadratic completion norm is bounded by the original norm. -/
theorem norm_completionEquiv_symm_le (x : Completion X) :
    ‖(completionEquiv q c hupper hlower).symm x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [completionEquiv_symm_coe]
  change ‖((show Carrier q from u) : Space q)‖ ≤ ‖(u : Completion X)‖
  rw [norm_coe, Completion.norm_coe]
  exact hupper u

omit c hupper hlower in
/-- The raw parallelogram identity passes to the completion by density. -/
theorem parallelogram
    (hq : ∀ x y : X, q (x + y) ^ 2 + q (x - y) ^ 2 = 2 * (q x ^ 2 + q y ^ 2))
    (x y : Space q) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u v
  rw [← Completion.coe_add (α := Carrier q), ← Completion.coe_sub (α := Carrier q)]
  simpa only [norm_coe] using hq u v

omit c hupper hlower in
/-- A quadratic seminorm gives the complete space a compatible real inner product. -/
@[instance_reducible] def innerProductSpace
    (hq : ∀ x y : X, q (x + y) ^ 2 + q (x - y) ^ 2 = 2 * (q x ^ 2 + q y ^ 2)) :
    InnerProductSpace ℝ (Space q) :=
  @InnerProductSpace.ofNorm ℝ inferInstance (Space q) inferInstance inferInstance fun x y ↦ by
    simpa only [sq] using parallelogram q hq x y

end SteklovLean.QuadraticRenormCompletion

section AxiomCheck

/-- info: 'SteklovLean.QuadraticRenormCompletion.norm_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.norm_carrier

/-- info: 'SteklovLean.QuadraticRenormCompletion.norm_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.norm_coe

/-- info: 'SteklovLean.QuadraticRenormCompletion.rawEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.rawEquiv

/-- info: 'SteklovLean.QuadraticRenormCompletion.completionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.completionEquiv

/-- info: 'SteklovLean.QuadraticRenormCompletion.completionEquiv_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.completionEquiv_coe

/-- info: 'SteklovLean.QuadraticRenormCompletion.completionEquiv_symm_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.completionEquiv_symm_coe

/-- info: 'SteklovLean.QuadraticRenormCompletion.norm_completionEquiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.norm_completionEquiv_le

/-- info: 'SteklovLean.QuadraticRenormCompletion.norm_completionEquiv_symm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.norm_completionEquiv_symm_le

/-- info: 'SteklovLean.QuadraticRenormCompletion.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.parallelogram

/-- info: 'SteklovLean.QuadraticRenormCompletion.innerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.QuadraticRenormCompletion.innerProductSpace

end AxiomCheck
