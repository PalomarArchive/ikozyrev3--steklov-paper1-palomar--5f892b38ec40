module

public import SteklovLean.PMapEigenbasis
public import SteklovLean.FiniteInitialEnumeration
public import Mathlib.Data.Prod.Lex

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped LinearPMap Topology
namespace SteklovLean.PMapEigenvalueEnumeration
open PMapEigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (D : PMapSpectral.SteklovOperator H)

/-- Order multiplicity slots by the actual eigenvalue, then by their finite index. -/
instance indexLinearOrder : LinearOrder (Index D) := by
  classical
  apply LinearOrder.lift' (fun i : Index D ↦ toLex ((i.1 : ℝ), (i.2 : ℕ)))
  intro i j h
  have hσ : i.1 = j.1 := Subtype.ext (congrArg (fun p : ℝ ×ₗ ℕ ↦ (ofLex p).1) h)
  rcases i with ⟨i, k⟩
  rcases j with ⟨j, l⟩
  dsimp only at hσ
  subst j
  have hk : k = l := Fin.ext (congrArg (fun p : ℝ ×ₗ ℕ ↦ (ofLex p).2) h)
  subst l
  rfl

/-- Projection to the genuine eigenvalue is monotone in this ordering. -/
theorem monotone_value : Monotone (fun i : Index D ↦ (i.1 : ℝ)) := by
  intro i j hij
  exact Prod.Lex.monotone_fst _ _ hij

/-- Only finitely many multiplicity slots lie below any fixed real bound.
This uses BOTH local finiteness of eigenvalues and finite multiplicity. -/
theorem finite_le {C : ℝ} (hC : D.FormBddBelow C) (R : ℝ) :
    {i : Index D | (i.1 : ℝ) ≤ R}.Finite := by
  have hs : {σ : Eigenvalues D | (σ : ℝ) ≤ R}.Finite := by
    apply ((D.finite_isEigenvalue (max |R| C)).preimage Subtype.val_injective.injOn).subset
    intro σ hσ
    refine ⟨σ.property, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hl := D.le_of_isEigenvalue hC σ.property
      have hm := le_max_right |R| C
      linarith
    · exact hσ.trans ((le_abs_self R).trans (le_max_left _ _))
  have ht : (⋃ σ ∈ {σ : Eigenvalues D | (σ : ℝ) ≤ R},
      range (fun j : Fin (Module.finrank ℝ (D.eigenspace σ)) ↦ (⟨σ, j⟩ : Index D))).Finite :=
    hs.biUnion (fun σ _ ↦ Set.finite_range _)
  apply ht.subset
  intro i hi
  exact mem_iUnion.mpr ⟨i.1, mem_iUnion.mpr ⟨hi, ⟨i.2, rfl⟩⟩⟩

variable {C : ℝ} (hC : D.FormBddBelow C) (hH : ¬ FiniteDimensional ℝ H)

/-- An exhaustive ordered bijection with all genuine multiplicity slots. -/
def enumeration : ℕ ≃o Index D := by
  let : Infinite (Index D) := index_infinite D hH
  apply Classical.choice
  apply FiniteInitialEnumeration.exists_orderIso
  intro i
  exact (finite_le D hC (i.1 : ℝ)).subset (fun _ hj ↦ monotone_value D hj)

/-- The ordered eigenvalue sequence, including each multiplicity slot. -/
def values (n : ℕ) : ℝ := ((enumeration D hC hH n).1 : ℝ)

/-- Eigenvalues are nondecreasing, so repeated values stay together. -/
theorem values_monotone : Monotone (values D hC hH) :=
  (monotone_value D).comp (enumeration D hC hH).monotone

/-- Every term is an eigenvalue of the original unbounded operator. -/
theorem values_isEigenvalue (n : ℕ) : D.IsEigenvalue (values D hC hH n) :=
  (enumeration D hC hH n).1.property

/-- The ordered sequence tends to positive infinity even with repeated values. -/
theorem values_tendsto_atTop : Tendsto (values D hC hH) atTop atTop := by
  rw [← Nat.cofinite_eq_atTop, Filter.tendsto_atTop]
  intro R
  rw [Filter.eventually_cofinite]
  apply ((finite_le D hC R).preimage (enumeration D hC hH).injective.injOn).subset
  intro n hn
  exact (not_le.mp hn).le

/-- Reindex the complete genuine eigenfunction basis by the ordered sequence. -/
def orderedBasis : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mk ((basis D).orthonormal.comp (enumeration D hC hH)
    (enumeration D hC hH).injective) (by
      rw [range_comp, (enumeration D hC hH).surjective.range_eq, image_univ,
        HilbertBasis.dense_span])

theorem orderedBasis_apply (n : ℕ) :
    orderedBasis D hC hH n = basis D (enumeration D hC hH n) := by
  exact congrFun (HilbertBasis.coe_mk _ _) n

/-- Every ordered basis function lies in the original domain and has the
corresponding eigenvalue. -/
theorem orderedBasis_eigenfunction (n : ℕ) :
    ∃ hn : orderedBasis D hC hH n ∈ D.S.domain,
      D.S ⟨orderedBasis D hC hH n, hn⟩ = values D hC hH n • orderedBasis D hC hH n := by
  rw [orderedBasis_apply]
  exact basis_eigenfunction D (enumeration D hC hH n)

/-- The occurrences of each genuine eigenvalue are in bijection with its
finite-dimensional multiplicity, not merely bounded by that multiplicity. -/
def multiplicityEquiv (σ : Eigenvalues D) :
    {n : ℕ // values D hC hH n = (σ : ℝ)} ≃ Fin (Module.finrank ℝ (D.eigenspace σ)) :=
  ((enumeration D hC hH).toEquiv.subtypeEquiv
    (q := fun i : Index D ↦ i.1 = σ)
    (fun _ ↦ Subtype.val_injective.eq_iff)).trans (Equiv.sigmaSubtype σ)

/-- The sequence repeats each eigenvalue exactly its eigenspace dimension times. -/
theorem multiplicity (σ : Eigenvalues D) :
    Nat.card {n : ℕ // values D hC hH n = (σ : ℝ)} = Module.finrank ℝ (D.eigenspace σ) := by
  simpa using Nat.card_congr (multiplicityEquiv D hC hH σ)

/-- The sequence contains every eigenvalue; no residual part is omitted. -/
theorem range_values : range (values D hC hH) = {σ : ℝ | D.IsEigenvalue σ} := by
  ext σ
  constructor
  · rintro ⟨n, rfl⟩
    exact values_isEigenvalue D hC hH n
  · intro hσ
    let s : Eigenvalues D := ⟨σ, hσ⟩
    let : FiniteDimensional ℝ (D.eigenspace s) := eigenspaceFinite D s
    have hpos : 0 < Module.finrank ℝ (D.eigenspace s) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
        (D.isEigenvalue_iff_eigenspace_ne_bot.mp hσ))
    let i : Index D := ⟨s, ⟨0, hpos⟩⟩
    exact ⟨(enumeration D hC hH).symm i,
      congrArg (fun j : Index D ↦ (j.1 : ℝ)) ((enumeration D hC hH).apply_symm_apply i)⟩

/-- The multiplicity count is valid for every real parameter, including
zero occurrences when the parameter is not an eigenvalue. -/
theorem multiplicity_all (σ : ℝ) :
    Nat.card {n : ℕ // values D hC hH n = σ} = Module.finrank ℝ (D.eigenspace σ) := by
  by_cases hσ : D.IsEigenvalue σ
  · exact multiplicity D hC hH ⟨σ, hσ⟩
  · have hz : D.eigenspace σ = ⊥ := by
      simpa only [D.isEigenvalue_iff_eigenspace_ne_bot, not_not] using hσ
    let : IsEmpty {n : ℕ // values D hC hH n = σ} :=
      ⟨fun n ↦ hσ (n.property ▸ values_isEigenvalue D hC hH n)⟩
    rw [hz]
    simp

/-- The complete expansion in the ordered eigenfunctions holds for every vector. -/
theorem hasSum_ordered (x : H) :
    HasSum (fun n : ℕ ↦ inner ℝ (orderedBasis D hC hH n) x • orderedBasis D hC hH n) x := by
  simpa only [HilbertBasis.repr_apply_apply] using (orderedBasis D hC hH).hasSum_repr x

include hC hH in
/-- The original operator has no bounded everywhere-defined extension on H.
Its unboundedness is a conclusion of the constructed spectrum, not terminology. -/
theorem not_bounded_extension :
    ¬ ∃ T : H →L[ℝ] H, ∀ x : D.S.domain, T (x : H) = D.S x := by
  rintro ⟨T, hT⟩
  obtain ⟨n, hn⟩ := ((values_tendsto_atTop D hC hH).eventually_gt_atTop ‖T‖).exists
  obtain ⟨hdom, he⟩ := orderedBasis_eigenfunction D hC hH n
  have hb := T.le_opNorm (orderedBasis D hC hH n)
  have hnorm := (orderedBasis D hC hH).orthonormal.norm_eq_one n
  rw [hT ⟨_, hdom⟩, he, norm_smul, Real.norm_eq_abs, hnorm, mul_one, mul_one] at hb
  exact (not_le.mpr hn) ((le_abs_self _).trans hb)

end SteklovLean.PMapEigenvalueEnumeration

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.indexLinearOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.indexLinearOrder

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.monotone_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.monotone_value

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.finite_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.finite_le

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.enumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.enumeration

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.values

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.values_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.values_monotone

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.values_isEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.values_isEigenvalue

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.values_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.values_tendsto_atTop

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.orderedBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.orderedBasis

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.orderedBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.orderedBasis_apply

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.orderedBasis_eigenfunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.orderedBasis_eigenfunction

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.multiplicityEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.multiplicityEquiv

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.multiplicity

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.range_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.range_values

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.hasSum_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.hasSum_ordered

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.not_bounded_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.not_bounded_extension

/-- info: 'SteklovLean.PMapEigenvalueEnumeration.multiplicity_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenvalueEnumeration.multiplicity_all
