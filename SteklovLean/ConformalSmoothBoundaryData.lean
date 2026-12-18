module

public import SteklovLean.ConformalDirichletModelTransport

@[expose] public section

/-! # The actual vector space of smooth boundary functions

The carrier consists of functions on the physical boundary. Smoothness is
checked on the actual boundary-coordinate readings of the zero extension,
not defined as the range of an assumed extension operator.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

open Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalSmoothBoundaryData

open ConformalSmoothBoundaryExtension ConformalDirichletModelTransport
open ConformalSmoothHarmonicSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The representative which assigns zero away from the physical boundary.
It is not claimed to be continuous as a function on the surface. -/
def zeroExtension : (((𝓡∂ 2).boundary M) → ℝ) →ₗ[ℝ] (M → ℝ) where
  toFun f q := if h : q ∈ (𝓡∂ 2).boundary M then f ⟨q, h⟩ else 0
  map_add' f g := by
    funext q
    by_cases hq : q ∈ (𝓡∂ 2).boundary M <;> simp [hq]
  map_smul' a f := by
    funext q
    by_cases hq : q ∈ (𝓡∂ 2).boundary M <;> simp [hq]

@[simp] theorem zeroExtension_at_boundary (f : ((𝓡∂ 2).boundary M) → ℝ)
    (q : (𝓡∂ 2).boundary M) : zeroExtension f q.1 = f q := by
  simp [zeroExtension, q.2]

/-- The raw coordinate-smooth representatives form a submodule. -/
def smoothBoundaryRepresentatives : Submodule ℝ (M → ℝ) where
  carrier := {f | IsSmoothBoundaryData (ContinuousLinearEquiv.refl ℝ Model2) f}
  zero_mem' := by
    intro c hc
    exact contDiffOn_const
  add_mem' := by
    intro f g hf hg c hc
    exact (hf c hc).add (hg c hc)
  smul_mem' := by
    intro a f hf c hc
    exact contDiffOn_const.mul (hf c hc)

/-- Literal smooth functions on the boundary, with pointwise vector-space
operations and coordinate-tested smoothness. -/
def smoothBoundaryData : Submodule ℝ (((𝓡∂ 2).boundary M) → ℝ) :=
  smoothBoundaryRepresentatives.comap zeroExtension

theorem mem_smoothBoundaryData_iff (f : ((𝓡∂ 2).boundary M) → ℝ) :
    f ∈ smoothBoundaryData ↔
      IsSmoothBoundaryData (ContinuousLinearEquiv.refl ℝ Model2) (zeroExtension f) :=
  Iff.rfl

/-- The trace of every smooth scalar is smooth in the actual boundary
coordinates, even though its zero extension need not be ambient smooth. -/
theorem boundaryRestriction_mem {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    boundaryRestriction (𝓡∂ 2) f ∈ smoothBoundaryData := by
  have hs := ConformalDirichletModelTransport.isSmoothBoundaryData_of_contMDiff
    (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm hf
  letI : IsManifold ((𝓡∂ 2).transContinuousLinearEquiv
      (ContinuousLinearEquiv.refl ℝ Model2)) ∞ M := by
    rw [trans_refl_eq]
    infer_instance
  apply hs.congr (ContinuousLinearEquiv.refl ℝ Model2)
  rw [trans_refl_eq]
  intro q hq
  exact (zeroExtension_at_boundary (boundaryRestriction (𝓡∂ 2) f) ⟨q, hq⟩).symm

/-- Restriction and the chosen raw representative agree at every boundary
point. This is a statement about actual values, with no quotient involved. -/
theorem zeroExtension_restriction_eqOn (f : M → ℝ) :
    EqOn (zeroExtension (boundaryRestriction (𝓡∂ 2) f)) f ((𝓡∂ 2).boundary M) :=
  fun q hq ↦ zeroExtension_at_boundary (boundaryRestriction (𝓡∂ 2) f) ⟨q, hq⟩

end SteklovLean.ConformalSmoothBoundaryData

/-- info: 'SteklovLean.ConformalSmoothBoundaryData.boundaryRestriction_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryData.boundaryRestriction_mem
