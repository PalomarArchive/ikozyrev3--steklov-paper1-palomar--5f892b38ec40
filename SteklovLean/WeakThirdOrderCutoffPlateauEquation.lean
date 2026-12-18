module

public import SteklovLean.WeakThirdOrderCutoff
public import SteklovLean.VariableEllipticWeakDivergence

@[expose] public section

/-!
# The third-order cutoff jet on its plateau

The compactly globalized jet must still satisfy the same local elliptic
equation on the next bootstrap patch.  This module proves the exact plateau
identities needed for that transfer.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace SteklovLean.WeakThirdOrderCutoffPlateauEquation

open WeakDeriv VariableEllipticWeakDivergence
open WeakThirdOrderCutoff

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Multiplying a weak jet by a cutoff does not alter its flux when every
coefficient is supported in the cutoff plateau. -/
theorem flux_first_eq
    (ψ f : E → ℝ) (G : Fin 2 → E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (hplateau : ∀ i j x, x ∈ tsupport (a i j) →
      ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (i : Fin 2) (x : E) :
    flux a (fun j ↦ first ψ f G w j) i x = flux a G i x := by
  simp only [flux]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hx : x ∈ tsupport (a i j)
  · rw [(jet_eq_of_eventually_one G
      (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) w (hplateau i j x hx)).2.1 j]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- An elliptic weak equation transfers verbatim from the original gradient
to the first representative of the cutoff jet under the same plateau
hypothesis. -/
theorem equation
    (ψ f : E → ℝ) (G : Fin 2 → E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ) (ρ : E → ℝ)
    (hplateau : ∀ i j x, x ∈ tsupport (a i j) →
      ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (horig : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ) =
        ∫ x, φ x * ρ x ∂μ) :
    ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ first ψ f G w j) i x ∂μ) =
          ∫ x, φ x * ρ x ∂μ := by
  intro φ hφ hφc
  calc
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux a (fun j ↦ first ψ f G w j) i x ∂μ) =
        ∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        change fderiv ℝ φ x (w i) * flux a (fun j ↦ first ψ f G w j) i x =
          fderiv ℝ φ x (w i) * flux a G i x
        rw [flux_first_eq ψ f G w a hplateau i x]
    _ = ∫ x, φ x * ρ x ∂μ := horig φ hφ hφc

/-- A local elliptic equation transfers to the first representative of the
cutoff jet when the cutoff is locally one throughout the test domain.  This
version retains the integrability witnesses required by a subsequently
localized physical equation. -/
theorem equation_on
    {U : Set E} (ψ f : E → ℝ) (G : Fin 2 → E → ℝ) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ) (ρ : E → ℝ)
    (hplateau : ∀ x ∈ U, ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (horig : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i, flux a G i x * fderiv ℝ φ x (w i)) μ ∧
      Integrable (fun x ↦ ρ x * φ x) μ ∧
      (∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ρ x * φ x ∂μ) :
    ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a (fun j ↦ first ψ f G w j) i x * fderiv ℝ φ x (w i)) μ ∧
      Integrable (fun x ↦ ρ x * φ x) μ ∧
      (∫ x, ∑ i,
        flux a (fun j ↦ first ψ f G w j) i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ρ x * φ x ∂μ := by
  intro φ hφ hφc hφU
  let LP : E → ℝ := fun x ↦ ∑ i,
    flux a (fun j ↦ first ψ f G w j) i x * fderiv ℝ φ x (w i)
  let LG : E → ℝ := fun x ↦ ∑ i,
    flux a G i x * fderiv ℝ φ x (w i)
  have hpoint (x : E) : LP x = LG x := by
    by_cases hx : x ∈ U
    · have hjet := jet_eq_of_eventually_one (ψ := ψ) (f := f) G
        (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) w (hplateau x hx)
      simp only [LP, LG]
      apply Finset.sum_congr rfl
      intro i _hi
      apply congrArg (fun z : ℝ ↦ z * fderiv ℝ φ x (w i))
      simp only [flux]
      apply Finset.sum_congr rfl
      intro j _hj
      rw [hjet.2.1 j]
    · have hxt : x ∉ tsupport φ := fun hmem ↦ hx (hφU hmem)
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
      simp only [LP, LG, hd, zero_apply, mul_zero, Finset.sum_const_zero]
  have ho := horig φ hφ hφc hφU
  have hLP : Integrable LP μ :=
    ho.1.congr (Eventually.of_forall fun x ↦ (hpoint x).symm)
  refine ⟨?_, ho.2.1, ?_⟩
  · simpa only [LP] using hLP
  · calc
      (∫ x, ∑ i,
        flux a (fun j ↦ first ψ f G w j) i x * fderiv ℝ φ x (w i) ∂μ) =
          ∫ x, LG x ∂μ := by
            apply integral_congr_ae
            exact Eventually.of_forall hpoint
      _ = ∫ x, ρ x * φ x ∂μ := ho.2.2

/-- A fourth derivative obtained for the cutoff third representative is a
fourth derivative of the original third representative on any inner
plateau. -/
theorem third_derivative_on_plateau
    {U : Set E} (ψ f : E → ℝ) (G : Fin 2 → E → ℝ)
    (H : Fin 2 → Fin 2 → E → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (Q : E → ℝ) (w : Fin 2 → E) (j k i q : Fin 2)
    (hplateau : ∀ x ∈ U, ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (hweak : HasWeakLineDerivAtOnLocallyL2 μ
      (third ψ f G H J w j k i) Q (w q) U) :
    HasWeakLineDerivAtOnLocallyL2 μ (J j k i) Q (w q) U := by
  apply hweak.congr_on
  · intro x hx
    exact (jet_eq_of_eventually_one G H J w (hplateau x hx)).2.2.2 j k i
  · intro _x _hx
    rfl

end SteklovLean.WeakThirdOrderCutoffPlateauEquation

/-- info: 'SteklovLean.WeakThirdOrderCutoffPlateauEquation.flux_first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakThirdOrderCutoffPlateauEquation.flux_first_eq

/-- info: 'SteklovLean.WeakThirdOrderCutoffPlateauEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakThirdOrderCutoffPlateauEquation.equation

/-- info: 'SteklovLean.WeakThirdOrderCutoffPlateauEquation.equation_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakThirdOrderCutoffPlateauEquation.equation_on

/-- info: 'SteklovLean.WeakThirdOrderCutoffPlateauEquation.third_derivative_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakThirdOrderCutoffPlateauEquation.third_derivative_on_plateau
