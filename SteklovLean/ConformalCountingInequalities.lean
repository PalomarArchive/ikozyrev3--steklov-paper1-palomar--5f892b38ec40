module

public import SteklovLean.ConformalSpectralRealization
public import SteklovLean.PMapSpectralCounting
public import SteklovLean.SymmetricInertia

@[expose] public section

/-!
# Both inertia bounds for the conformal Krein realization

The counting functions include the actual unbounded eigenspace multiplicities.
The inertia uses the genuine finite-dimensional spectrum of `M`. The proof
applies the form comparison to the negative and positive eigenbasis readings
of `Ψ† f`; their required signs are proved, not supplied as hypotheses.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalCountingInequalities

open ConformalKreinClassification ConformalSpectralRealization PMapSpectralCounting SymmetricInertia

variable {E H : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (D : PMapSpectral.SteklovOperator H) (h0 : D.FormBddBelow 0)
variable (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (hM : M.IsSymmetric)

/-- Negative directions of `M` bound how much the spectral count can increase. -/
theorem count_upper (τ : ℝ) :
    count (realization D h0 Ψ M hM) τ ≤ count D τ + nMinus M hM := by
  classical
  have h := count_le_count_add_of_form_le_on_ker D (realization D h0 Ψ M hM)
    h0 (realization_formBddBelow D h0 Ψ M hM) (le_refl _)
    ((negativeReading M hM).comp Ψ.adjoint.toLinearMap) (by
      intro x hx
      have hB : 0 ≤ inner ℝ (perturbation Ψ M (x : H)) (x : H) := by
        rw [perturbation_inner_self]
        exact nonneg_of_negativeReading_zero M hM _ hx
      change inner ℝ (D.S x) (x : H) ≤
        inner ℝ (perturbation Ψ M (x : H) + D.S x) (x : H)
      rw [inner_add_left]
      linarith) τ
  simpa only [nMinus, Nat.card_eq_fintype_card] using h

/-- Positive directions of `M` bound how much the spectral count can decrease. -/
theorem count_lower_add (τ : ℝ) :
    count D τ ≤ count (realization D h0 Ψ M hM) τ + nPlus M hM := by
  classical
  have h := count_le_count_add_of_form_le_on_ker (realization D h0 Ψ M hM) D
    (realization_formBddBelow D h0 Ψ M hM) h0 (le_refl _)
    ((positiveReading M hM).comp Ψ.adjoint.toLinearMap) (by
      intro x hx
      have hB : inner ℝ (perturbation Ψ M (x : H)) (x : H) ≤ 0 := by
        rw [perturbation_inner_self]
        exact nonpos_of_positiveReading_zero M hM _ hx
      change inner ℝ (perturbation Ψ M (x : H) + D.S x) (x : H) ≤
        inner ℝ (D.S x) (x : H)
      rw [inner_add_left]
      linarith) τ
  simpa only [nPlus, Nat.card_eq_fintype_card] using h

/-- The two inequalities of the paper, for every real strict threshold.
Natural subtraction is equivalent here to the additive lower bound above. -/
theorem counting_inequalities (τ : ℝ) :
    count D τ - nPlus M hM ≤ count (realization D h0 Ψ M hM) τ ∧
      count (realization D h0 Ψ M hM) τ ≤ count D τ + nMinus M hM := by
  have hl := count_lower_add D h0 Ψ M hM τ
  exact ⟨by omega, count_upper D h0 Ψ M hM τ⟩

/-- The total number of negative eigenvalues, with multiplicities, is at most `n₋(M)`. -/
theorem negative_count_le : count (realization D h0 Ψ M hM) 0 ≤ nMinus M hM := by
  have h := count_upper D h0 Ψ M hM 0
  simpa only [count_zero_of_nonneg D h0, zero_add] using h

theorem negative_count_le_dimension :
    count (realization D h0 Ψ M hM) 0 ≤ Module.finrank ℝ E :=
  (negative_count_le D h0 Ψ M hM).trans (nMinus_le_finrank M hM)

theorem negative_count_le_rank :
    count (realization D h0 Ψ M hM) 0 ≤ Module.finrank ℝ (LinearMap.range M) :=
  (negative_count_le D h0 Ψ M hM).trans (nMinus_le_rank M hM)

/-- Full coordinate multiplicity exhausts the negative spectrum. Only the
geometric production of these independent eigenfunctions remains an input. -/
theorem negative_spectrum_of_full_multiplicity (hN : 0 < Module.finrank ℝ E)
    (hcoord : Module.finrank ℝ E ≤
      Module.finrank ℝ ((realization D h0 Ψ M hM).eigenspace (-1))) :
    Module.finrank ℝ ((realization D h0 Ψ M hM).eigenspace (-1)) = Module.finrank ℝ E ∧
      ∀ s : ℝ, s < 0 → ((realization D h0 Ψ M hM).IsEigenvalue s ↔ s = -1) := by
  let D' := realization D h0 Ψ M hM
  have hb := realization_formBddBelow D h0 Ψ M hM
  change Module.finrank ℝ E ≤ Module.finrank ℝ (D'.eigenspace (-1)) at hcoord
  have he : D'.IsEigenvalue (-1) := by
    by_contra h
    have hz : D'.eigenspace (-1) = ⊥ := by
      simpa only [D'.isEigenvalue_iff_eigenspace_ne_bot, not_not] using h
    rw [hz, finrank_bot] at hcoord
    omega
  have hl := eigenspace_finrank_le_count D' hb he (by norm_num : (-1 : ℝ) < 0)
  have hu := negative_count_le_dimension D h0 Ψ M hM
  change count D' 0 ≤ Module.finrank ℝ E at hu
  have hdim : Module.finrank ℝ (D'.eigenspace (-1)) = Module.finrank ℝ E := by omega
  refine ⟨hdim, ?_⟩
  intro s hs
  constructor
  · intro he'
    exact only_below_of_count_le_multiplicity D' hb he (by norm_num) (by omega) s he' hs
  · rintro rfl
    exact he

/-- The assertion about the entire negative resolvent-defined spectrum. -/
theorem negative_spectrum_eq_singleton (hN : 0 < Module.finrank ℝ E)
    (hcoord : Module.finrank ℝ E ≤
      Module.finrank ℝ ((realization D h0 Ψ M hM).eigenspace (-1))) :
    {s : ℝ | s ∈ PMapRealSpectrum.spectrum (realization D h0 Ψ M hM).S ∧ s < 0} = {-1} ∧
      Module.finrank ℝ ((realization D h0 Ψ M hM).eigenspace (-1)) = Module.finrank ℝ E := by
  obtain ⟨hdim, he⟩ := negative_spectrum_of_full_multiplicity D h0 Ψ M hM hN hcoord
  refine ⟨?_, hdim⟩
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, PMapRealSpectrum.mem_spectrum_iff]
  constructor
  · rintro ⟨hs, hn⟩
    exact (he s hn).mp hs
  · rintro rfl
    exact ⟨(he (-1) (by norm_num)).mpr rfl, by norm_num⟩

end SteklovLean.ConformalCountingInequalities

/-- info: 'SteklovLean.ConformalCountingInequalities.counting_inequalities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCountingInequalities.counting_inequalities

/-- info: 'SteklovLean.ConformalCountingInequalities.negative_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCountingInequalities.negative_count_le

/-- info: 'SteklovLean.ConformalCountingInequalities.negative_count_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCountingInequalities.negative_count_le_rank

/-- info: 'SteklovLean.ConformalCountingInequalities.negative_spectrum_of_full_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCountingInequalities.negative_spectrum_of_full_multiplicity

/-- info: 'SteklovLean.ConformalCountingInequalities.negative_spectrum_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCountingInequalities.negative_spectrum_eq_singleton
