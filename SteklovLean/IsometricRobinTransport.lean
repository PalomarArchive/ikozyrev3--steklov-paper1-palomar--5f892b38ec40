module

public import SteklovLean.CompactResolverOperator

@[expose] public section

/-!
# Transport of a Robin resolver and its exact inverse domain

Conjugation by a surjective linear isometry preserves the actual bounded
resolver, its range domain, and the action of `K⁻¹ - I`. No domain or
identification of classical data is assumed. This adapter applies to the
physical boundary L² isometry of a conformal filling.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Function Set
open scoped LinearPMap

namespace SteklovLean.IsometricRobinTransport

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  (U : H ≃ₗᵢ[ℝ] G) (K : H →L[ℝ] H)

/-- The same Robin response in the target Hilbert space. -/
def response : G →L[ℝ] G :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (K.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem response_apply (x : G) : response U K x = U (K (U.symm x)) := rfl

@[simp] theorem response_apply_map (x : H) : response U K (U x) = U (K x) := by
  simp

theorem injective (hK : Injective K) : Injective (response U K) :=
  U.injective.comp (hK.comp U.symm.injective)

theorem compact (hK : IsCompactOperator (K : H → H)) :
    IsCompactOperator (response U K : G → G) :=
  (hK.comp_clm U.symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    U.toContinuousLinearEquiv.toContinuousLinearMap

theorem denseRange (hK : DenseRange K) : DenseRange (response U K) :=
  U.surjective.denseRange.comp
    (hK.comp U.symm.surjective.denseRange K.continuous) U.continuous

theorem selfAdjoint (hK : IsSelfAdjoint K) : IsSelfAdjoint (response U K) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  obtain ⟨a, rfl⟩ := U.surjective x
  obtain ⟨b, rfl⟩ := U.surjective y
  change inner ℝ (response U K (U a)) (U b) = inner ℝ (U a) (response U K (U b))
  simp only [response_apply_map, U.inner_map_map]
  exact hK.isSymmetric a b

theorem nonnegative (hK : ∀ x, 0 ≤ inner ℝ (K x) x) :
    ∀ x, 0 ≤ inner ℝ (response U K x) x := by
  intro x
  obtain ⟨a, rfl⟩ := U.surjective x
  simpa only [response_apply_map, U.inner_map_map] using hK a

theorem sharp_nonnegative (hK : ∀ x, 0 ≤ inner ℝ (x - K x) (K x)) :
    ∀ x, 0 ≤ inner ℝ (x - response U K x) (response U K x) := by
  intro x
  obtain ⟨a, rfl⟩ := U.surjective x
  simpa only [response_apply_map, ← map_sub, U.inner_map_map] using hK a

/-- The full unbounded domain is carried exactly onto the full target domain. -/
theorem mem_domain_iff (x : H) :
    U x ∈ (CompactResolverOperator.shiftedInverse (response U K)).domain ↔
      x ∈ (CompactResolverOperator.shiftedInverse K).domain := by
  rw [CompactResolverOperator.shiftedInverse_domain,
    CompactResolverOperator.shiftedInverse_domain]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨U.symm y, U.injective hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨U y, ?_⟩
    change response U K (U y) = U x
    rw [response_apply_map, show K y = x from hy]

/-- Exact intertwining on every vector of the unbounded domain. -/
theorem shiftedInverse_map (hK : Injective K)
    (x : (CompactResolverOperator.shiftedInverse K).domain) :
    CompactResolverOperator.shiftedInverse (response U K)
      ⟨U (x : H), (mem_domain_iff U K (x : H)).mpr x.property⟩ =
        U (CompactResolverOperator.shiftedInverse K x) := by
  have hx : (x : H) ∈ LinearMap.range K.toLinearMap := by
    rw [← CompactResolverOperator.shiftedInverse_domain]
    exact x.property
  obtain ⟨y, hy⟩ := hx
  have heq : x = CompactResolverOperator.resolverValue K y := Subtype.ext hy.symm
  subst x
  have htarget :
      (⟨U (CompactResolverOperator.resolverValue K y : H),
        (mem_domain_iff U K _).mpr (CompactResolverOperator.resolverValue K y).property⟩ :
          (CompactResolverOperator.shiftedInverse (response U K)).domain) =
      CompactResolverOperator.resolverValue (response U K) (U y) := by
    apply Subtype.ext
    exact (response_apply_map U K y).symm
  rw [htarget, CompactResolverOperator.shiftedInverse_apply_resolver _ (injective U K hK),
    CompactResolverOperator.shiftedInverse_apply_resolver _ hK,
    response_apply_map, map_sub]

/-- Classical Robin data retain their exact response after transport. -/
theorem response_normal_add_trace (x y : H) (h : K (y + x) = x) :
    response U K (U y + U x) = U x := by
  rw [← map_add, response_apply_map, h]

/-- A classical Robin identity gives target domain membership and the literal
normal action, without assuming the action of the unbounded operator. -/
theorem classical_action (hK : Injective K) (x y : H) (h : K (y + x) = x) :
    ∃ hx : U x ∈ (CompactResolverOperator.shiftedInverse (response U K)).domain,
      CompactResolverOperator.shiftedInverse (response U K) ⟨U x, hx⟩ = U y := by
  have hr := response_normal_add_trace U K x y h
  have hm : U x ∈ (CompactResolverOperator.shiftedInverse (response U K)).domain := by
    rw [← hr]
    exact CompactResolverOperator.mem_shiftedInverse_domain _ _
  refine ⟨hm, ?_⟩
  have heq : (⟨U x, hm⟩ : (CompactResolverOperator.shiftedInverse (response U K)).domain) =
      CompactResolverOperator.resolverValue (response U K) (U y + U x) := Subtype.ext hr.symm
  rw [heq, CompactResolverOperator.shiftedInverse_apply_resolver _ (injective U K hK), hr]
  abel

/-- The transported resolver supplies all spectral operator fields. -/
def operator (hc : IsCompactOperator (K : H → H)) (hs : IsSelfAdjoint K)
    (hi : Injective K) (hd : DenseRange K) : PMapSpectral.SteklovOperator G :=
  CompactResolverOperator.operator (response U K) (compact U K hc)
    (selfAdjoint U K hs) (injective U K hi) (denseRange U K hd)

end SteklovLean.IsometricRobinTransport

/-- info: 'SteklovLean.IsometricRobinTransport.shiftedInverse_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricRobinTransport.shiftedInverse_map

/-- info: 'SteklovLean.IsometricRobinTransport.classical_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricRobinTransport.classical_action

/-- info: 'SteklovLean.IsometricRobinTransport.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricRobinTransport.operator
