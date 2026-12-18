module

public import SteklovLean.ConformalGlobalKernelDimension

@[expose] public section

/-!
# Packaging geometric corrected modes in the literal global kernel

This module isolates the final subtype conversion for the paper's literal
space. A linear family of actual functions, together with its proved
harmonicity, zero trace and endwise principal-part estimate, canonically
becomes a linear map into the zero-boundary kernel. Its coefficient map is
the identity.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SteklovLean.ConformalGlobalCorrectedModes

open ConformalGlobalAdmissibleSpace
open ConformalGlobalKernelDimension
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility

variable {M J B : Type*} [TopologicalSpace M] [Fintype J]
  [AddCommGroup B] [Module ℝ B]

/-- The exact geometric output needed to place corrected principal parts in
the paper's literal zero-boundary kernel. -/
structure Data (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ))
    (trace : (M → ℝ) →ₗ[ℝ] B) where
  raw : Coefficients J order →ₗ[ℝ] (M → ℝ)
  raw_mem_smoothHarmonic : ∀ c, raw c ∈ smoothHarmonic
  raw_hasCoefficients : ∀ c,
    HasCoefficients order R (chartReadings p (raw c)) c
  raw_trace : ∀ c, trace (raw c) = 0

namespace Data

variable {order : J → ℕ} {R : J → ℝ}
  {p : J → OpenPartialHomeomorph M ℂ}
  {smoothHarmonic : Submodule ℝ (M → ℝ)}
  {trace : (M → ℝ) →ₗ[ℝ] B}
  (D : Data order R p smoothHarmonic trace)

/-- The geometric family as a literal kernel-valued linear map. -/
def modes :
    Coefficients J order →ₗ[ℝ]
      zeroBoundaryKernel order R p smoothHarmonic trace :=
  D.raw.codRestrict _ fun c ↦
    (mem_zeroBoundaryKernel_iff order R p smoothHarmonic trace (D.raw c)).2
      ⟨D.raw_mem_smoothHarmonic c, ⟨c, D.raw_hasCoefficients c⟩,
        D.raw_trace c⟩

@[simp] theorem modes_coe (c : Coefficients J order) :
    (D.modes c : M → ℝ) = D.raw c :=
  rfl

/-- Canonical coefficient extraction reads every packaged corrected mode
as its prescribed coefficient vector. -/
theorem kernelCoefficientMap_modes (hR : ∀ l, 0 < R l)
    (c : Coefficients J order) :
    kernelCoefficientMap order R hR p smoothHarmonic trace (D.modes c) = c := by
  apply globalCoefficientMap_eq_of_hasCoefficients order R hR p
  exact D.raw_hasCoefficients c

/-- Once zero-coefficient uniqueness is known, the packaged geometric modes
give the exact dimension formula for the literal global kernel. -/
theorem finrank_zeroBoundaryKernel (D : Data order R p smoothHarmonic trace)
    (hR : ∀ l, 0 < R l)
    (hunique :
      ∀ u : zeroBoundaryKernel order R p smoothHarmonic trace,
        kernelCoefficientMap order R hR p smoothHarmonic trace u = 0 →
          u = 0) :
    Module.finrank ℝ
      (zeroBoundaryKernel order R p smoothHarmonic trace) =
        ∑ l, (2 * order l + 1) :=
  ConformalGlobalKernelDimension.finrank_zeroBoundaryKernel
    order R hR p smoothHarmonic trace hunique (modes D)
      (kernelCoefficientMap_modes D hR)

end Data

end SteklovLean.ConformalGlobalCorrectedModes

section AxiomCheck

/-- info: 'SteklovLean.ConformalGlobalCorrectedModes.Data.modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalGlobalCorrectedModes.Data.modes

/-- info: 'SteklovLean.ConformalGlobalCorrectedModes.Data.finrank_zeroBoundaryKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalGlobalCorrectedModes.Data.finrank_zeroBoundaryKernel

end AxiomCheck
