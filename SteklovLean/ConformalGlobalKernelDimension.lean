module

public import SteklovLean.ConformalSmoothHarmonicSpace

@[expose] public section

/-!
# Exact dimension of the literal global zero-boundary kernel

The paper's global function space has no natural Banach norm at the point
where its algebraic dimension is computed.  This module therefore gives the
correct purely linear interface.  If zero principal coefficients imply that
a member of `K` is zero, and the geometric cutoff/Poisson construction
provides a corrected mode for every coefficient vector, then coefficient
extraction is a linear equivalence and `dim K` is the required sum.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SteklovLean.ConformalGlobalKernelDimension

open ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData

variable {M J B : Type*} [TopologicalSpace M] [Fintype J]
  [AddCommGroup B] [Module ℝ B]

variable (order : J → ℕ) (R : J → ℝ) (hR : ∀ l, 0 < R l)
  (p : J → OpenPartialHomeomorph M ℂ)
  (smoothHarmonic : Submodule ℝ (M → ℝ))
  (trace : (M → ℝ) →ₗ[ℝ] B)

local notation "K" =>
  zeroBoundaryKernel order R p smoothHarmonic trace

local notation "coeff" =>
  kernelCoefficientMap order R hR p smoothHarmonic trace

/-- Removable-singularity and zero-Dirichlet uniqueness make principal
coefficient extraction injective on the literal global `K`. -/
theorem coefficientMap_injective_of_zero_unique
    (hunique : ∀ u : K, coeff u = 0 → u = 0) :
    Function.Injective coeff := by
  intro u v huv
  apply sub_eq_zero.mp
  apply hunique (u - v)
  rw [map_sub, huv, sub_self]

/-- Corrected modes give surjectivity of coefficient extraction. -/
theorem coefficientMap_surjective_of_modes
    (modes : Coefficients J order →ₗ[ℝ] K)
    (hread : ∀ c, coeff (modes c) = c) :
    Function.Surjective coeff :=
  fun c ↦ ⟨modes c, hread c⟩

/-- The canonical coefficient equivalence on the paper's literal kernel.
Its inverse is exactly the supplied corrected-mode construction. -/
def coefficientLinearEquiv
    (hunique : ∀ u : K, coeff u = 0 → u = 0)
    (modes : Coefficients J order →ₗ[ℝ] K)
    (hread : ∀ c, coeff (modes c) = c) :
    K ≃ₗ[ℝ] Coefficients J order :=
  LinearEquiv.mk coeff modes
    (fun u ↦ by
      apply coefficientMap_injective_of_zero_unique
        order R hR p smoothHarmonic trace hunique
      exact hread (coeff u))
    hread

@[simp] theorem coefficientLinearEquiv_apply
    (hunique : ∀ u : K, coeff u = 0 → u = 0)
    (modes : Coefficients J order →ₗ[ℝ] K)
    (hread : ∀ c, coeff (modes c) = c) (u : K) :
    coefficientLinearEquiv order R hR p smoothHarmonic trace
      hunique modes hread u = coeff u :=
  rfl

@[simp] theorem coefficientLinearEquiv_symm_apply
    (hunique : ∀ u : K, coeff u = 0 → u = 0)
    (modes : Coefficients J order →ₗ[ℝ] K)
    (hread : ∀ c, coeff (modes c) = c)
    (c : Coefficients J order) :
    (coefficientLinearEquiv order R hR p smoothHarmonic trace
      hunique modes hread).symm c = modes c :=
  rfl

/-- Exact dimension of the literal global zero-boundary kernel, derived
from geometric uniqueness and corrected modes rather than assumed. -/
theorem finrank_zeroBoundaryKernel
    (hunique : ∀ u : K, coeff u = 0 → u = 0)
    (modes : Coefficients J order →ₗ[ℝ] K)
    (hread : ∀ c, coeff (modes c) = c) :
    Module.finrank ℝ K = ∑ l, (2 * order l + 1) := by
  rw [(coefficientLinearEquiv order R hR p smoothHarmonic trace
    hunique modes hread).finrank_eq]
  exact finrank_coefficients J order

/-- The corrected mode with prescribed coefficients is unique. -/
theorem modes_unique
    (hunique : ∀ u : K, coeff u = 0 → u = 0)
    {modes₁ modes₂ : Coefficients J order →ₗ[ℝ] K}
    (hread₁ : ∀ c, coeff (modes₁ c) = c)
    (hread₂ : ∀ c, coeff (modes₂ c) = c) :
    modes₁ = modes₂ := by
  apply LinearMap.ext
  intro c
  apply coefficientMap_injective_of_zero_unique
    order R hR p smoothHarmonic trace hunique
  rw [hread₁, hread₂]

end SteklovLean.ConformalGlobalKernelDimension

section AxiomCheck

open SteklovLean.ConformalGlobalKernelDimension

/-- info: 'SteklovLean.ConformalGlobalKernelDimension.coefficientLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficientLinearEquiv

/-- info: 'SteklovLean.ConformalGlobalKernelDimension.finrank_zeroBoundaryKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finrank_zeroBoundaryKernel

end AxiomCheck
