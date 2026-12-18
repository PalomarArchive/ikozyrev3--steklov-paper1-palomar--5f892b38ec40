module

public import SteklovLean.PMapQuadraticForm
public import SteklovLean.PMapEigenvalueEnumeration

@[expose] public section

/-!
# Glazman's variational characterization with exact multiplicities

Count actual eigenbasis slots below a strict threshold. Their span attains
this count; every subspace of the original domain with strictly negative
shifted form has dimension at most this count. Finite dimensionality of
such a subspace is a conclusion, not a hidden assumption.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.PMapSpectralCounting

open PMapEigenbasis PMapQuadraticForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (D : PMapSpectral.SteklovOperator H)

/-- All multiplicity slots with eigenvalue strictly below `τ`. -/
abbrev Below (τ : ℝ) := {i : Index D // (i.1 : ℝ) < τ}

/-- The strict spectral counting function, including multiplicities. -/
def count (τ : ℝ) : ℕ := Nat.card (Below D τ)

theorem finite_below {C : ℝ} (hC : D.FormBddBelow C) (τ : ℝ) : Finite (Below D τ) := by
  have hf : {i : Index D | (i.1 : ℝ) < τ}.Finite :=
    (PMapEigenvalueEnumeration.finite_le D hC τ).subset (by
      intro i hi
      change (i.1 : ℝ) < τ at hi
      change (i.1 : ℝ) ≤ τ
      exact le_of_lt hi)
  exact hf.to_subtype

/-- The actual spectral subspace, as a subspace of the original domain. -/
def belowSpace (τ : ℝ) : Submodule ℝ D.S.domain :=
  Submodule.span ℝ (Set.range (fun i : Below D τ ↦ basisDomain D i))

theorem below_linearIndependent (τ : ℝ) :
    LinearIndependent ℝ (fun i : Below D τ ↦ basisDomain D i) := by
  apply LinearIndependent.of_comp D.S.domain.subtype
  exact (basis D).orthonormal.linearIndependent.comp _ Subtype.val_injective

theorem belowSpace_finiteDimensional {C : ℝ} (hC : D.FormBddBelow C) (τ : ℝ) :
    FiniteDimensional ℝ (belowSpace D τ) := by
  let := finite_below D hC τ
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem finrank_belowSpace {C : ℝ} (hC : D.FormBddBelow C) (τ : ℝ) :
    Module.finrank ℝ (belowSpace D τ) = count D τ := by
  let := finite_below D hC τ
  let : Fintype (Below D τ) := Fintype.ofFinite _
  rw [belowSpace, finrank_span_eq_card (below_linearIndependent D τ), count, Nat.card_eq_fintype_card]

theorem high_coefficients_zero_of_mem_belowSpace (τ : ℝ) (x : D.S.domain)
    (hx : x ∈ belowSpace D τ) (i : Index D) (hi : τ ≤ (i.1 : ℝ)) :
    inner ℝ (basis D i) (x : H) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    change inner ℝ (basis D i) (basis D j) = 0
    apply (basis D).orthonormal.inner_eq_zero
    intro he
    have hj := j.property
    rw [← he] at hj
    exact (not_lt_of_ge hi) hj
  | zero => exact inner_zero_right _
  | add y z hy hz hy' hz' =>
    change inner ℝ (basis D i) ((y : H) + (z : H)) = 0
    rw [inner_add_right, hy', hz', add_zero]
  | smul a y hy hy' =>
    change inner ℝ (basis D i) (a • (y : H)) = 0
    rw [real_inner_smul_right, hy', mul_zero]

/-- Negativity is required on every nonzero vector of the whole subspace. -/
def IsNegative (τ : ℝ) (V : Submodule ℝ D.S.domain) : Prop :=
  ∀ x : V, (x : D.S.domain) ≠ 0 → form D τ (x : D.S.domain) < 0

theorem belowSpace_isNegative (τ : ℝ) : IsNegative D τ (belowSpace D τ) := by
  intro x hx
  apply form_neg_of_high_coefficients_zero D τ (x : D.S.domain)
  · intro hz
    exact hx (Subtype.ext hz)
  · exact high_coefficients_zero_of_mem_belowSpace D τ (x : D.S.domain) x.property

/-- Reading only the finitely many coefficients below the threshold. -/
def belowReading (τ : ℝ) : D.S.domain →ₗ[ℝ] (Below D τ → ℝ) :=
  LinearMap.pi (fun i ↦ (innerSL ℝ (basis D i)).toLinearMap.comp D.S.domain.subtype)

theorem belowReading_injective_on_negative (τ : ℝ) (V : Submodule ℝ D.S.domain)
    (hV : IsNegative D τ V) : Function.Injective ((belowReading D τ).comp V.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  by_contra hx0
  have hl := hV x hx0
  have hn := form_nonneg_of_low_coefficients_zero D τ (x : D.S.domain) (by
    intro i hi
    exact congrFun hx ⟨i, hi⟩)
  exact (not_lt_of_ge hn) hl

/-- Glazman's upper bound, including the finiteness conclusion. -/
theorem negative_finrank_le_count {C : ℝ} (hC : D.FormBddBelow C) (τ : ℝ)
    (V : Submodule ℝ D.S.domain) (hV : IsNegative D τ V) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ count D τ := by
  let := finite_below D hC τ
  let : Fintype (Below D τ) := Fintype.ofFinite _
  have hinj := belowReading_injective_on_negative D τ V hV
  refine ⟨FiniteDimensional.of_injective _ hinj, ?_⟩
  have he := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fintype_fun_eq_card, count, Nat.card_eq_fintype_card] using he

/-- The spectral count is attained and is the largest possible negative dimension. -/
theorem glazman {C : ℝ} (hC : D.FormBddBelow C) (τ : ℝ) :
    ∃ V : Submodule ℝ D.S.domain, FiniteDimensional ℝ V ∧ IsNegative D τ V ∧
      Module.finrank ℝ V = count D τ ∧
      ∀ W : Submodule ℝ D.S.domain, IsNegative D τ W →
        FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ Module.finrank ℝ V := by
  refine ⟨belowSpace D τ, belowSpace_finiteDimensional D hC τ,
    belowSpace_isNegative D τ, finrank_belowSpace D hC τ, ?_⟩
  intro W hW
  rw [finrank_belowSpace D hC τ]
  exact negative_finrank_le_count D hC τ W hW

/-- This is also the number of terms below the threshold in the ordered eigenvalue
sequence, with all the multiplicities proved by the existing enumeration. -/
theorem count_eq_ordered_count {C : ℝ} (hC : D.FormBddBelow C)
    (hH : ¬ FiniteDimensional ℝ H) (τ : ℝ) :
    count D τ = Nat.card {n : ℕ // PMapEigenvalueEnumeration.values D hC hH n < τ} := by
  exact (Nat.card_congr ((PMapEigenvalueEnumeration.enumeration D hC hH).toEquiv.subtypeEquiv
    (p := fun n ↦ PMapEigenvalueEnumeration.values D hC hH n < τ)
    (q := fun i : Index D ↦ (i.1 : ℝ) < τ) (fun _ ↦ Iff.rfl))).symm

theorem count_zero_of_nonneg (h0 : D.FormBddBelow 0) : count D 0 = 0 := by
  have hnonneg (i : Index D) : 0 ≤ (i.1 : ℝ) := by
    simpa only [neg_zero] using D.le_of_isEigenvalue h0 i.1.property
  let : IsEmpty (Below D 0) := ⟨fun i ↦ (not_lt_of_ge (hnonneg i)) i.property⟩
  simp [count]

/-- Include all multiplicity slots of one eigenvalue below a threshold. -/
def eigenSlotsBelow {s τ : ℝ} (hs : D.IsEigenvalue s) (hsτ : s < τ)
    (j : Fin (Module.finrank ℝ (D.eigenspace s))) : Below D τ :=
  ⟨⟨⟨s, hs⟩, j⟩, hsτ⟩

theorem eigenSlotsBelow_injective {s τ : ℝ} (hs : D.IsEigenvalue s) (hsτ : s < τ) :
    Function.Injective (eigenSlotsBelow D hs hsτ) := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Below D τ ↦ z.val.2.val) h)

theorem eigenspace_finrank_le_count {C s τ : ℝ} (hC : D.FormBddBelow C)
    (hs : D.IsEigenvalue s) (hsτ : s < τ) : Module.finrank ℝ (D.eigenspace s) ≤ count D τ := by
  let := finite_below D hC τ
  let : Fintype (Below D τ) := Fintype.ofFinite _
  simpa only [Fintype.card_fin, count, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_injective _ (eigenSlotsBelow_injective D hs hsτ)

/-- If one eigenspace fills the whole count, every eigenvalue below the threshold
must equal that eigenvalue. This rules out additional negative eigenvalues. -/
theorem only_below_of_count_le_multiplicity {C s τ : ℝ} (hC : D.FormBddBelow C)
    (hs : D.IsEigenvalue s) (hsτ : s < τ)
    (hcount : count D τ ≤ Module.finrank ℝ (D.eigenspace s)) :
    ∀ t : ℝ, D.IsEigenvalue t → t < τ → t = s := by
  let := finite_below D hC τ
  let : Fintype (Below D τ) := Fintype.ofFinite _
  have hsurj : Function.Surjective (eigenSlotsBelow D hs hsτ) := by
    by_contra h
    have hc := Fintype.card_lt_of_injective_not_surjective _
      (eigenSlotsBelow_injective D hs hsτ) h
    exact (not_lt_of_ge hcount) (by
      simpa only [count, Nat.card_eq_fintype_card, Fintype.card_fin] using hc)
  intro t ht htτ
  let := eigenspaceFinite D ⟨t, ht⟩
  have hp : 0 < Module.finrank ℝ (D.eigenspace t) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (D.isEigenvalue_iff_eigenspace_ne_bot.mp ht))
  obtain ⟨j, hj⟩ := hsurj ⟨⟨⟨t, ht⟩, ⟨0, hp⟩⟩, htτ⟩
  exact (congrArg (fun z : Below D τ ↦ (z.val.1 : ℝ)) hj).symm

/-- A form comparison outside at most `card J` linear constraints gives a
spectral count comparison. The smaller form may have the larger domain. -/
theorem count_le_count_add_of_form_le_on_ker (D' : PMapSpectral.SteklovOperator H)
    {C C' : ℝ} (hC : D.FormBddBelow C) (hC' : D'.FormBddBelow C')
    (hdom : D'.S.domain ≤ D.S.domain) {J : Type*} [Fintype J]
    (T : H →ₗ[ℝ] (J → ℝ))
    (hT : ∀ x : D'.S.domain, T (x : H) = 0 →
      inner ℝ (D.S ⟨(x : H), hdom x.property⟩) (x : H) ≤ inner ℝ (D'.S x) (x : H))
    (τ : ℝ) : count D' τ ≤ count D τ + Fintype.card J := by
  let := finite_below D hC τ
  let : Fintype (Below D τ) := Fintype.ofFinite _
  let V := belowSpace D' τ
  let F : V →ₗ[ℝ] ((Below D τ → ℝ) × (J → ℝ)) :=
    (((belowReading D τ).comp (Submodule.inclusion hdom)).prod
      (T.comp D'.S.domain.subtype)).comp V.subtype
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hx0
    have hf : F x = 0 := hx
    have ht : T ((x : D'.S.domain) : H) = 0 := congrArg Prod.snd hf
    have hlow : ∀ i : Index D, (i.1 : ℝ) < τ →
        inner ℝ (basis D i) ((x : D'.S.domain) : H) = 0 := by
      intro i hi
      exact congrFun (congrArg Prod.fst hf) ⟨i, hi⟩
    have hnonneg := form_nonneg_of_low_coefficients_zero D τ
      ⟨((x : D'.S.domain) : H), hdom (x : D'.S.domain).property⟩ hlow
    have hlt := belowSpace_isNegative D' τ x hx0
    have hle := hT (x : D'.S.domain) ht
    unfold form at hnonneg hlt
    linarith
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [V, finrank_belowSpace D' hC' τ, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, count] using hdim

end SteklovLean.PMapSpectralCounting

/-- info: 'SteklovLean.PMapSpectralCounting.glazman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectralCounting.glazman

/-- info: 'SteklovLean.PMapSpectralCounting.count_le_count_add_of_form_le_on_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectralCounting.count_le_count_add_of_form_le_on_ker

/-- info: 'SteklovLean.PMapSpectralCounting.count_eq_ordered_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapSpectralCounting.count_eq_ordered_count
