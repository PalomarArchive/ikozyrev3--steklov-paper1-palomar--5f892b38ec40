module

public import SteklovLean.EuclideanC1Integration
public import SteklovLean.EuclideanClosable
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-!
# Whole-space Green identity for a C1 matrix flux

Compact support of the test removes every boundary term.  This is the
interior counterpart of the one-sided half-space Green identity used by the
boundary-patch assembly.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped ContDiff BigOperators

namespace SteklovLean.WholeSpaceC1FluxGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E)

/-- The directional derivative of one flux component has the classical
product-rule expansion used in divergence form. -/
theorem fderiv_flux_component
    {A ψ : E → ℝ} (hA : ContDiff ℝ 1 A) (hψ : ContDiff ℝ 2 ψ)
    (i j : Fin 2) (x : E) :
    fderiv ℝ (fun y ↦ A y * fderiv ℝ ψ y (b j)) x (b i) =
      A x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) x (b i) +
        fderiv ℝ A x (b i) * fderiv ℝ ψ x (b j) := by
  have hAd : DifferentiableAt ℝ A x :=
    (hA.differentiable (by norm_num)).differentiableAt
  have hD : ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y (b j)) :=
    (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hDd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y (b j)) x :=
    (hD.differentiable (by norm_num)).differentiableAt
  change (fderiv ℝ (A * fun y ↦ fderiv ℝ ψ y (b j)) x) (b i) = _
  rw [fderiv_mul hAd hDd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Integration by parts for one matrix-flux component on the whole model
space. -/
theorem component_green
    {A ψ φ : E → ℝ} (hA : ContDiff ℝ 1 A)
    (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (i j : Fin 2) :
    (∫ x, A x * fderiv ℝ ψ x (b j) * fderiv ℝ φ x (b i) ∂μ) =
      -∫ x, (A x *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) x (b i) +
        fderiv ℝ A x (b i) * fderiv ℝ ψ x (b j)) * φ x ∂μ := by
  let F : E → ℝ := fun x ↦ A x * fderiv ℝ ψ x (b j)
  have hF : ContDiff ℝ 1 F := by
    exact hA.mul ((hψ.fderiv_right (by norm_num)).clm_apply contDiff_const)
  have hibp := EuclideanC1Integration.integral_fderiv_mul_test
    (μ := μ) (b i) isOpen_univ hF.contDiffOn hφ hφc (subset_univ _)
  dsimp only [F] at hibp
  simp_rw [fderiv_flux_component b hA hψ i j] at hibp
  linarith only [hibp]

/-- Whole-space Green identity for a finite `2 × 2` divergence-form
matrix.  Both integrability statements are derived from the compact support
of the test and its first derivatives. -/
theorem green
    {A : Fin 2 → Fin 2 → E → ℝ} {u φ : E → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (A i j))
    (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    let energy : E → ℝ := fun x ↦ ∑ i, ∑ j,
      A i j x * fderiv ℝ u x (b j) * fderiv ℝ φ x (b i)
    let bulk : E → ℝ := fun x ↦ ∑ i, ∑ j,
      (A i j x *
          fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i) +
        fderiv ℝ (A i j) x (b i) * fderiv ℝ u x (b j)) * φ x
    Integrable energy μ ∧ Integrable bulk μ ∧
      (∫ x, energy x ∂μ) = -∫ x, bulk x ∂μ := by
  dsimp only
  have hdu (j : Fin 2) : Continuous (fun x ↦ fderiv ℝ u x (b j)) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hddu (i j : Fin 2) : Continuous
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) := by
    have hdu' : ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x (b j)) :=
      (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact (hdu'.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdA (i j : Fin 2) : Continuous
      (fun x ↦ fderiv ℝ (A i j) x (b i)) :=
    ((hA i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ (i : Fin 2) : Continuous (fun x ↦ fderiv ℝ φ x (b i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have henergy (i j : Fin 2) : Integrable
      (fun x ↦ A i j x * fderiv ℝ u x (b j) * fderiv ℝ φ x (b i)) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hA i j).continuous.mul (hdu j)).mul (hdφ i)
    · exact (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (b i)).mul_left
  have hbulk (i j : Fin 2) : Integrable
      (fun x ↦ (A i j x *
          fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i) +
        fderiv ℝ (A i j) x (b i) * fderiv ℝ u x (b j)) * φ x) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((hA i j).continuous.mul (hddu i j)).add
        ((hdA i j).mul (hdu j))).mul hφ.continuous
    · exact hφc.mul_left
  have henergySum : Integrable (fun x ↦ ∑ i, ∑ j,
      A i j x * fderiv ℝ u x (b j) * fderiv ℝ φ x (b i)) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ (fun j _ ↦ henergy i j))
  have hbulkSum : Integrable (fun x ↦ ∑ i, ∑ j,
      (A i j x *
          fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i) +
        fderiv ℝ (A i j) x (b i) * fderiv ℝ u x (b j)) * φ x) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ (fun j _ ↦ hbulk i j))
  refine ⟨henergySum, hbulkSum, ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ (fun j _ ↦ henergy i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ henergy _ j)]
  rw [integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ (fun j _ ↦ hbulk i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hbulk _ j)]
  simp_rw [component_green μ b (hA _ _) hu hφ hφc]
  simp only [Finset.sum_neg_distrib]

end SteklovLean.WholeSpaceC1FluxGreen

section AxiomCheck

/-- info: 'SteklovLean.WholeSpaceC1FluxGreen.fderiv_flux_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholeSpaceC1FluxGreen.fderiv_flux_component

/-- info: 'SteklovLean.WholeSpaceC1FluxGreen.component_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholeSpaceC1FluxGreen.component_green

/-- info: 'SteklovLean.WholeSpaceC1FluxGreen.green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholeSpaceC1FluxGreen.green

end AxiomCheck
