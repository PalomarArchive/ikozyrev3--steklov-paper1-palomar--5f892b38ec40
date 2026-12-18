module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Finite-dimensional families of `Lᵖ` representatives

A pointwise linear family of measurable functions whose every member belongs
to `Lᵖ` induces a linear map into the quotient `Lp` space.  If the parameter
space is finite dimensional, this map is automatically continuous.  This is
the small functional-analytic bridge needed to feed finite collections of
geometric loads into continuous Hilbert-space solution operators.
-/

noncomputable section

open MeasureTheory

namespace SteklovLean.FiniteDimensionalMemLpFamily

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A pointwise linear family, all of whose members are in `Lᵖ`, as a
linear map into the quotient `Lp` space. -/
def toLpLinear (mu : Measure X) (L : V →ₗ[ℝ] (X → ℝ))
    (hL : ∀ v, MemLp (L v) 2 mu) : V →ₗ[ℝ] Lp ℝ 2 mu where
  toFun v := (hL v).toLp (L v)
  map_add' v w := by
    calc
      (hL (v + w)).toLp (L (v + w)) =
          ((hL v).add (hL w)).toLp (L v + L w) := by
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall (fun x ↦ by simp)
      _ = (hL v).toLp (L v) + (hL w).toLp (L w) :=
        MemLp.toLp_add (hL v) (hL w)
  map_smul' a v := by
    calc
      (hL (a • v)).toLp (L (a • v)) =
          ((hL v).const_smul a).toLp (a • L v) := by
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall (fun x ↦ by simp)
      _ = a • (hL v).toLp (L v) := MemLp.toLp_const_smul a (hL v)

@[simp] theorem toLpLinear_apply (mu : Measure X)
    (L : V →ₗ[ℝ] (X → ℝ)) (hL : ∀ v, MemLp (L v) 2 mu) (v : V) :
    toLpLinear mu L hL v = (hL v).toLp (L v) := rfl

variable [FiniteDimensional ℝ V]

/-- On a finite-dimensional parameter space the induced `Lp`-valued linear
map is continuous, with no separate uniform estimate required. -/
def toLpContinuousLinear (mu : Measure X)
    (L : V →ₗ[ℝ] (X → ℝ)) (hL : ∀ v, MemLp (L v) 2 mu) :
    V →L[ℝ] Lp ℝ 2 mu :=
  (toLpLinear mu L hL).toContinuousLinearMap

@[simp] theorem toLpContinuousLinear_apply (mu : Measure X)
    (L : V →ₗ[ℝ] (X → ℝ)) (hL : ∀ v, MemLp (L v) 2 mu) (v : V) :
    toLpContinuousLinear mu L hL v = (hL v).toLp (L v) := rfl

end SteklovLean.FiniteDimensionalMemLpFamily

section AxiomCheck

/-- info: 'SteklovLean.FiniteDimensionalMemLpFamily.toLpContinuousLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteDimensionalMemLpFamily.toLpContinuousLinear

end AxiomCheck
