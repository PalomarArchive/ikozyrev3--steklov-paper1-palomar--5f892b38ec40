module

public import SteklovLean.LocalPiolaCoefficients
public import SteklovLean.LocalWeakDivergenceTransport
public import SteklovLean.WeakC1Multiplier

@[expose] public section

/-! # The scalar weak chain rule for the actual local coordinate change

The source Piola field is constructed from true cofactors. Multiplication of
the original weak scalar by that field and divergence transport prove the
inverse-coordinate weak derivative, including integrability of all C1 tests.
-/

noncomputable section
open MeasureTheory Set Filter Function Module
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LocalWeakChainRule
open WeakDeriv LocalPiolaCoefficients LocalHaarJacobian LocalWeakDivergenceTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (b : Basis (Fin 2) ℝ E) (e : OpenPartialHomeomorph E F)

/-- The expected derivative is the original covector evaluated on the true
inverse differential, in the original basis. -/
def inverseFirst (g : Fin 2 → E → ℝ) (w : F) (y : F) : ℝ :=
  ∑ i, b.coord i (fderiv ℝ e.symm y w) * g i (e.symm y)

variable {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem scalar_vector_divergence {U : Set E} (hU : IsOpen U)
    (f : E → ℝ) (g A : Fin 2 → E → ℝ)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (b i) U)
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) U)
    (hdiv : ∀ x ∈ U, (∑ i, fderiv ℝ (A i) x (b i)) = 0) :
    ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun x ↦ fderiv ℝ ψ x (∑ i, (A i x * f x) • b i)) μ ∧
      Integrable (fun x ↦ (∑ i, A i x * g i x) * ψ x) μ ∧
      (∫ x, fderiv ℝ ψ x (∑ i, (A i x * f x) • b i) ∂μ) =
        -(∫ x, (∑ i, A i x * g i x) * ψ x ∂μ) := by
  intro ψ hψ hψc hψU
  have hm (i : Fin 2) := WeakC1Multiplier.mul_contDiffOn (H i) hU (hA i)
  let q : Fin 2 → E → ℝ := fun i x ↦ A i x * g i x + f x * fderiv ℝ (A i) x (b i)
  have hi (i : Fin 2) := WeakC1Tests.integrable_mul_fderiv_test (b i)
    ((hm i).2 (tsupport ψ) hψc hψU).1 hψ hψc Subset.rfl
  have hj (i : Fin 2) : Integrable (fun x ↦ q i x * ψ x) μ :=
    integrable_mul_test_of_memLp_restrict
      ((hm i).2 (tsupport ψ) hψc hψU).2 hψ.continuous hψc Subset.rfl
  have hw (i : Fin 2) := WeakC1Tests.weak_identity (hm i) hU hψ hψc hψU
  have hq (x : E) : (∑ i, q i x) * ψ x = (∑ i, A i x * g i x) * ψ x := by
    by_cases hx : x ∈ U
    · have h := hdiv x hx
      simp only [Fin.sum_univ_two] at h
      simp only [Fin.sum_univ_two, q]
      linear_combination (f x * ψ x) * h
    · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hψU ht)), mul_zero, mul_zero]
  have hil : Integrable (fun x ↦ fderiv ℝ ψ x (∑ i, (A i x * f x) • b i)) μ := by
    apply ((hi 0).add (hi 1)).congr
    exact Eventually.of_forall fun x ↦ by
      simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul, Pi.add_apply]
  have hir : Integrable (fun x ↦ (∑ i, A i x * g i x) * ψ x) μ := by
    apply ((hj 0).add (hj 1)).congr
    exact Eventually.of_forall fun x ↦ by simpa only [Fin.sum_univ_two, add_mul, Pi.add_apply] using hq x
  refine ⟨hil, hir, ?_⟩
  calc
    _ = (∫ x, (A 0 x * f x) * fderiv ℝ ψ x (b 0) ∂μ) +
          ∫ x, (A 1 x * f x) * fderiv ℝ ψ x (b 1) ∂μ := by
      simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
      exact integral_add (hi 0) (hi 1)
    _ = -(∫ x, q 0 x * ψ x ∂μ) + -(∫ x, q 1 x * ψ x ∂μ) := by rw [hw 0, hw 1]
    _ = -(∫ x, (∑ i, q i x) * ψ x ∂μ) := by
      simp only [Fin.sum_univ_two, add_mul, integral_add (hj 0) (hj 1)]
      ring
    _ = _ := congrArg Neg.neg (integral_congr_ae (Eventually.of_forall hq))

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (L : E ≃L[ℝ] F) (ν : Measure F) [ν.IsAddHaarMeasure]

/-- Every compact C1 target test has integrable scalar and derivative pairings
and satisfies the actual inverse-coordinate chain rule. Source scalar regularity
is only weak local L2 regularity; positivity is required of the actual Jacobian. -/
theorem weak_identity (he : ContDiffOn ℝ 2 e e.source)
    (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hj : ∀ x ∈ e.source, 0 < jacobian L e x)
    (f : E → ℝ) (g : Fin 2 → E → ℝ)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (b i) e.source) (w : F) :
    ∀ φ : F → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
      Integrable (fun y ↦ f (e.symm y) * fderiv ℝ φ y w) ν ∧
      Integrable (fun y ↦ inverseFirst b e g w y * φ y) ν ∧
      (∫ y, f (e.symm y) * fderiv ℝ φ y w ∂ν) =
        -(∫ y, inverseFirst b e g w y * φ y ∂ν) := by
  let A := coeff b L e w
  let V : E → E := fun x ↦ ∑ i, (A i x * f x) • b i
  let S : E → ℝ := fun x ↦ ∑ i, A i x * g i x
  have hed : DifferentiableOn ℝ e e.source := he.differentiableOn (by norm_num)
  have hid : DifferentiableOn ℝ e.symm e.target := hi.differentiableOn (by norm_num)
  have hsource := scalar_vector_divergence b e.open_source f g A H
    (contDiffOn_coeff b L e he w) (fun x hx ↦ sum_fderiv_coeff b L e he w hx)
  have ht := LocalWeakDivergenceTransport.weak_divergence L e μ ν (he.of_le (by norm_num))
    (fun x hx ↦ (hj x hx).ne') V S hsource
  have hV (y : F) (hy : y ∈ e.target) : transportFlux L e V y = f (e.symm y) • w := by
    have hx := e.map_target hy
    have hp := hj _ hx
    have hv : V (e.symm y) = f (e.symm y) • ∑ i, coeff b L e w i (e.symm y) • b i := by
      simp only [V, A, Finset.smul_sum, smul_smul, mul_comm]
    rw [transportFlux, hv, map_smul, fderiv_vector b L e hed w hx, abs_of_pos hp]
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  have hS (y : F) (hy : y ∈ e.target) : transportSource L e S y = inverseFirst b e g w y := by
    have hx := e.map_target hy
    have hp := hj _ hx
    dsimp only [transportSource, S, A, inverseFirst]
    simp_rw [coeff_eq_inverse_derivative b L e hed hid w _ hx, e.right_inv hy]
    rw [abs_of_pos hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  intro φ hφ hφc hφU
  have htφ := ht φ hφ hφc hφU
  have hv : (fun y ↦ fderiv ℝ φ y (transportFlux L e V y)) =
      (fun y ↦ f (e.symm y) * fderiv ℝ φ y w) := by
    funext y
    by_cases hy : y ∈ e.target
    · rw [hV y hy, map_smul, smul_eq_mul]
    · rw [fderiv_of_notMem_tsupport ℝ (fun hs ↦ hy (hφU hs))]
      simp
  have hs : (fun y ↦ transportSource L e S y * φ y) =
      (fun y ↦ inverseFirst b e g w y * φ y) := by
    funext y
    by_cases hy : y ∈ e.target
    · rw [hS y hy]
    · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hy (hφU hs)), mul_zero, mul_zero]
  rwa [hv, hs] at htφ

/-- The original smooth-test weak derivative predicate follows, with the
candidate given by the true inverse differential rather than supplied data. -/
theorem weak_derivative (he : ContDiffOn ℝ 2 e e.source)
    (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hj : ∀ x ∈ e.source, 0 < jacobian L e x)
    (f : E → ℝ) (g : Fin 2 → E → ℝ)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 μ f (g i) (b i) e.source) (w : F) :
    HasWeakLineDerivAtOn ν (f ∘ e.symm) (inverseFirst b e g w) w e.target := by
  intro φ hφ hφc hφU
  exact (weak_identity b e L ν he hi hj f g H w φ (hφ.of_le (by simp)) hφc hφU).2.2

end SteklovLean.LocalWeakChainRule

/-- info: 'SteklovLean.LocalWeakChainRule.inverseFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakChainRule.inverseFirst

/-- info: 'SteklovLean.LocalWeakChainRule.weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakChainRule.weak_identity

/-- info: 'SteklovLean.LocalWeakChainRule.weak_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakChainRule.weak_derivative
