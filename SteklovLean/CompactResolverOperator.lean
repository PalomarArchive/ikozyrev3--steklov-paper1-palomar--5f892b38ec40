module

public import SteklovLean.PMapSpectral

@[expose] public section

/-!
# An unbounded operator reconstructed from an injective compact resolver

If a bounded self-adjoint operator `K` is injective and has dense range, its
partial inverse on `range K` is a densely defined symmetric operator.  Shifting
that inverse by `-I` produces `S = K⁻¹ - I`, so that `K = (S + I)⁻¹` exactly.

This file packages that elementary reconstruction as a genuine
`PMapSpectral.SteklovOperator`.  It is independent of the geometric source of
`K`; in the conformal Paper 1 application, `K` is the compact intrinsic Robin
response.
-/

noncomputable section

set_option autoImplicit false

open Function Set
open scoped LinearPMap

namespace SteklovLean.CompactResolverOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded map viewed as an everywhere-defined partial map. -/
def resolverP (K : H →L[ℝ] H) : H →ₗ.[ℝ] H := K.toPMap ⊤

/-- The unbounded inverse of `K`, with its honest domain `range K`. -/
noncomputable def inverse (K : H →L[ℝ] H) : H →ₗ.[ℝ] H := (resolverP K).inverse

/-- The operator whose resolvent at `-1` is `K`: `S = K⁻¹ - I`. -/
noncomputable def shiftedInverse (K : H →L[ℝ] H) : H →ₗ.[ℝ] H :=
  { domain := (inverse K).domain
    toFun := (((-1 : ℝ) • (LinearMap.id : H →ₗ[ℝ] H)).comp
      (inverse K).domain.subtype) + (inverse K).toFun }

/-- The exact domain is the algebraic range of the bounded resolver. -/
theorem shiftedInverse_domain (K : H →L[ℝ] H) :
    (shiftedInverse K).domain = LinearMap.range K.toLinearMap := by
  rw [shiftedInverse, inverse, LinearPMap.inverse_domain]
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩

/-- The canonical domain vector represented by a resolver value. Keeping this
subtype witness explicit avoids hiding the inverse domain behind proof casts. -/
noncomputable def resolverValue (K : H →L[ℝ] H) (x : H) : (inverse K).domain :=
  ⟨K x, by
    rw [inverse, LinearPMap.inverse_domain]
    exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩⟩

@[simp] theorem resolverValue_coe (K : H →L[ℝ] H) (x : H) :
    ((resolverValue K x : (inverse K).domain) : H) = K x := rfl

/-- Injectivity of `K` is exactly triviality of the partial resolver kernel. -/
theorem resolverP_ker_eq_bot (K : H →L[ℝ] H) (hinj : Injective K) :
    (resolverP K).ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply hinj
  change K (x : H) = 0 at hx
  change K (x : H) = K 0
  rw [hx, map_zero]

/-- Every resolver value belongs to the exact domain of `K⁻¹ - I`. -/
theorem mem_shiftedInverse_domain (K : H →L[ℝ] H) (x : H) :
    K x ∈ (shiftedInverse K).domain := by
  change K x ∈ (inverse K).domain
  exact (resolverValue K x).property

/-- The partial inverse recovers the input on every resolver value. -/
theorem inverse_apply_resolver (K : H →L[ℝ] H) (hinj : Injective K) (x : H) :
    inverse K ⟨K x, by
      rw [inverse, LinearPMap.inverse_domain]
      exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩⟩ = x := by
  exact LinearPMap.inverse_apply_eq (resolverP_ker_eq_bot K hinj)
    (x := ⟨x, Submodule.mem_top⟩) rfl

/-- On a resolver value, `K⁻¹ - I` is exactly `x - K x`. -/
theorem shiftedInverse_apply_resolver (K : H →L[ℝ] H) (hinj : Injective K) (x : H) :
    shiftedInverse K (resolverValue K x) = x - K x := by
  change (-1 : ℝ) • K x + inverse K (resolverValue K x) = x - K x
  rw [show inverse K _ = x by
    exact LinearPMap.inverse_apply_eq (resolverP_ker_eq_bot K hinj)
      (x := ⟨x, Submodule.mem_top⟩) rfl]
  module

/-- The right resolvent identity `(S + I) K = I`. -/
theorem shiftedInverse_add_apply_resolver (K : H →L[ℝ] H) (hinj : Injective K) (x : H) :
    shiftedInverse K (resolverValue K x) + K x = x := by
  rw [shiftedInverse_apply_resolver K hinj]
  abel

/-- The bounded resolver recovers every vector in the domain after applying `S + I`. -/
theorem resolver_apply_shiftedInverse_add (K : H →L[ℝ] H) (hinj : Injective K)
    (x : (shiftedInverse K).domain) :
    K (shiftedInverse K x + (x : H)) = (x : H) := by
  have hxrange : (x : H) ∈ LinearMap.range K.toLinearMap := by
    rw [← shiftedInverse_domain K]
    exact x.property
  rcases hxrange with ⟨y, hy⟩
  have hx : x = resolverValue K y := Subtype.ext hy.symm
  rw [hx, shiftedInverse_apply_resolver K hinj]
  simp

/-- The partial inverse of a symmetric injective resolver is formally symmetric. -/
theorem inverse_isFormalAdjoint (K : H →L[ℝ] H) (hinj : Injective K)
    (hsymm : K.toLinearMap.IsSymmetric) :
    (inverse K).IsFormalAdjoint (inverse K) := by
  intro x y
  have hxrange := x.property
  have hyrange := y.property
  change (x : H) ∈ (resolverP K).inverse.domain at hxrange
  change (y : H) ∈ (resolverP K).inverse.domain at hyrange
  rw [LinearPMap.inverse_domain] at hxrange hyrange
  rcases hxrange with ⟨a, ha⟩
  rcases hyrange with ⟨b, hb⟩
  have hma : K a ∈ (inverse K).domain := by
    rw [inverse, LinearPMap.inverse_domain]
    exact ⟨⟨a, Submodule.mem_top⟩, rfl⟩
  have hmb : K b ∈ (inverse K).domain := by
    rw [inverse, LinearPMap.inverse_domain]
    exact ⟨⟨b, Submodule.mem_top⟩, rfl⟩
  have hx : x = ⟨K a, hma⟩ := Subtype.ext ha.symm
  have hy : y = ⟨K b, hmb⟩ := Subtype.ext hb.symm
  rw [hx, hy, inverse_apply_resolver K hinj, inverse_apply_resolver K hinj]
  exact (hsymm a b).symm

/-- Subtracting the identity preserves formal symmetry of the partial inverse. -/
theorem shiftedInverse_isFormalAdjoint (K : H →L[ℝ] H) (hinj : Injective K)
    (hsymm : K.toLinearMap.IsSymmetric) :
    (shiftedInverse K).IsFormalAdjoint (shiftedInverse K) := by
  intro x y
  change inner ℝ ((-1 : ℝ) • (x : H) + inverse K x) (y : H) =
    inner ℝ (x : H) ((-1 : ℝ) • (y : H) + inverse K y)
  rw [inner_add_left, inner_add_right, inverse_isFormalAdjoint K hinj hsymm x y]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]

/-- Dense range of `K` is dense domain of the reconstructed operator. -/
theorem shiftedInverse_dense_domain (K : H →L[ℝ] H) (hdense : DenseRange K) :
    Dense ((shiftedInverse K).domain : Set H) := by
  rw [shiftedInverse_domain]
  have hrange : ((LinearMap.range K.toLinearMap : Submodule ℝ H) : Set H) = Set.range K := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, hx⟩
  rw [hrange]
  exact hdense

/-- Positivity of the resolver gives the sharp elementary lower bound
`⟪(K⁻¹-I)x,x⟫ ≥ -‖x‖²` on the exact range domain. -/
theorem shiftedInverse_lower_bound (K : H →L[ℝ] H) (hinj : Injective K)
    (hpos : ∀ y : H, 0 ≤ inner ℝ (K y) y) (x : (shiftedInverse K).domain) :
    -(1 : ℝ) * ‖(x : H)‖ ^ 2 ≤ inner ℝ (shiftedInverse K x) (x : H) := by
  have hxrange : (x : H) ∈ LinearMap.range K.toLinearMap := by
    rw [← shiftedInverse_domain K]
    exact x.property
  rcases hxrange with ⟨y, hy⟩
  have hx : x = resolverValue K y := Subtype.ext hy.symm
  have hS : shiftedInverse K x = y - K y := by
    rw [hx]
    exact shiftedInverse_apply_resolver K hinj y
  have hp : 0 ≤ inner ℝ y (K y) := by
    rw [real_inner_comm]
    exact hpos y
  rw [hS, ← hy]
  rw [inner_sub_left]
  change -(1 : ℝ) * ‖K y‖ ^ 2 ≤ inner ℝ y (K y) - inner ℝ (K y) (K y)
  rw [real_inner_self_eq_norm_sq]
  linarith

/-- If the resolver satisfies the sharper factorization inequality
`0 ≤ ⟪y-Ky,Ky⟫`, then the reconstructed operator is nonnegative on its exact
range domain. -/
theorem shiftedInverse_nonnegative (K : H →L[ℝ] H) (hinj : Injective K)
    (hsharp : ∀ y : H, 0 ≤ inner ℝ (y - K y) (K y))
    (x : (shiftedInverse K).domain) :
    0 ≤ inner ℝ (shiftedInverse K x) (x : H) := by
  have hxrange : (x : H) ∈ LinearMap.range K.toLinearMap := by
    rw [← shiftedInverse_domain K]
    exact x.property
  rcases hxrange with ⟨y, hy⟩
  have hx : x = resolverValue K y := Subtype.ext hy.symm
  rw [hx, shiftedInverse_apply_resolver K hinj]
  exact hsharp y

/-- An injective compact self-adjoint dense-range map is the exact resolvent at
`-1` of the reconstructed unbounded self-adjoint operator `K⁻¹ - I`. -/
noncomputable def operator (K : H →L[ℝ] H) (hcompact : IsCompactOperator (K : H → H))
    (hself : IsSelfAdjoint K) (hinj : Injective K) (hdense : DenseRange K) :
    SteklovLean.PMapSpectral.SteklovOperator H where
  S := shiftedInverse K
  dense_domain := shiftedInverse_dense_domain K hdense
  symm := shiftedInverse_isFormalAdjoint K hinj hself.isSymmetric
  lam := 1
  R := K
  R_compact := hcompact
  R_mem := mem_shiftedInverse_domain K
  R_right := fun x => by
    rw [one_smul]
    exact shiftedInverse_add_apply_resolver K hinj x
  R_left := fun x => by
    rw [one_smul]
    exact resolver_apply_shiftedInverse_add K hinj x

/-- The reconstructed operator is self-adjoint by the checked real-resolvent criterion. -/
theorem shiftedInverse_isSelfAdjoint (K : H →L[ℝ] H)
    (hcompact : IsCompactOperator (K : H → H)) (hself : IsSelfAdjoint K)
    (hinj : Injective K) (hdense : DenseRange K) :
    IsSelfAdjoint (shiftedInverse K) :=
  SteklovLean.PMapSpectral.SteklovOperator.isSelfAdjoint
    (D := operator K hcompact hself hinj hdense)

/-- The reconstructed operator carries the lower form bound required by the
ordered spectral API. -/
theorem operator_formBddBelow (K : H →L[ℝ] H)
    (hcompact : IsCompactOperator (K : H → H)) (hself : IsSelfAdjoint K)
    (hinj : Injective K) (hdense : DenseRange K)
    (hpos : ∀ y : H, 0 ≤ inner ℝ (K y) y) :
    (operator K hcompact hself hinj hdense).FormBddBelow 1 :=
  shiftedInverse_lower_bound K hinj hpos

/-- The nonnegative form bound inherited from a resolver factorization
inequality. -/
theorem operator_formBddBelow_zero (K : H →L[ℝ] H)
    (hcompact : IsCompactOperator (K : H → H)) (hself : IsSelfAdjoint K)
    (hinj : Injective K) (hdense : DenseRange K)
    (hsharp : ∀ y : H, 0 ≤ inner ℝ (y - K y) (K y)) :
    (operator K hcompact hself hinj hdense).FormBddBelow 0 := by
  change ∀ x : (operator K hcompact hself hinj hdense).S.domain,
    -(0 : ℝ) * ‖(x : H)‖ ^ 2 ≤
      inner ℝ ((operator K hcompact hself hinj hdense).S x) (x : H)
  rw [show (operator K hcompact hself hinj hdense).S = shiftedInverse K by rfl]
  intro x
  simpa only [zero_mul, neg_zero] using shiftedInverse_nonnegative K hinj hsharp x

end SteklovLean.CompactResolverOperator
