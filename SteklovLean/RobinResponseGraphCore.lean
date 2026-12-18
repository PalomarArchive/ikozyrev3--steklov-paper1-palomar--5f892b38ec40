module

public import SteklovLean.CompactResolverOperator
public import SteklovLean.EmbeddedSteklovGraph
public import SteklovLean.RobinResponseDomainCriterion

@[expose] public section

/-!
# Graph cores for a bijective regularizing response lift

If `K = emb ∘ T` and the regularizing lift `T` is bijective, the partial
operator `K⁻¹ - I` is the embedded bounded conormal on the physical domain.
Every dense compatible subspace of that physical domain is then a graph core.
-/

noncomputable section
set_option autoImplicit false

open Function
open scoped LinearPMap

namespace SteklovLean.RobinResponseGraphCore

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The bounded equivalence supplied by a bijective response lift. -/
noncomputable def liftEquiv (T : H →L[ℝ] V) (hT : Injective T)
    (hsurj : Surjective T) : H ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT) (LinearMap.range_eq_top.mpr hsurj)

/-- On the physical domain, the conormal is the Robin load minus its trace. -/
noncomputable def conormal (emb : V →L[ℝ] H) (T : H →L[ℝ] V)
    (hT : Injective T) (hsurj : Surjective T) : V →L[ℝ] H :=
  (liftEquiv T hT hsurj).symm.toContinuousLinearMap - emb

/-- The canonical conormal supplied by a bijective regularizing lift satisfies
the Robin response equation on every physical datum. -/
theorem response_conormal_add_emb
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hfactor : emb.comp T = K) (hT : Injective T) (hsurj : Surjective T)
    (v : V) :
    K (conormal emb T hT hsurj v + emb v) = emb v := by
  let E : H ≃L[ℝ] V := liftEquiv T hT hsurj
  have hTE : T (E.symm v) = v := by
    change E (E.symm v) = v
    exact E.apply_symm_apply v
  have hload : conormal emb T hT hsurj v + emb v = E.symm v := by
    change (E.symm v - emb v) + emb v = E.symm v
    abel
  rw [hload]
  calc
    K (E.symm v) = emb (T (E.symm v)) :=
      (DFunLike.congr_fun hfactor (E.symm v)).symm
    _ = emb v := congrArg emb hTE

/-- An injective Robin response admits at most one bounded conormal satisfying
the response equation.  Thus a Green conormal is identified with the
canonical `T⁻¹ - emb` by proving the Robin identity alone. -/
theorem conormal_unique_of_response
    (emb : V →L[ℝ] H) (K : H →L[ℝ] H) (hK : Injective K)
    (N₁ N₂ : V →L[ℝ] H)
    (hN₁ : ∀ v, K (N₁ v + emb v) = emb v)
    (hN₂ : ∀ v, K (N₂ v + emb v) = emb v) :
    N₁ = N₂ := by
  ext v
  apply add_right_cancel (b := emb v)
  apply hK
  exact (hN₁ v).trans (hN₂ v).symm

/-- Embedded physical data belong to the exact shifted-inverse domain once
the regularizing response lift is onto. -/
theorem emb_mem_shiftedInverse_domain
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K)
    (hsurj : Surjective T) (v : V) :
    emb v ∈ (CompactResolverOperator.shiftedInverse K).domain := by
  rw [CompactResolverOperator.shiftedInverse_domain,
    RobinResponseDomainCriterion.range_eq_iff_surjective
      emb T K hemb hfactor |>.mpr hsurj]
  exact LinearMap.mem_range_self emb.toLinearMap v

/-- A bijective factorizing lift identifies `K⁻¹ - I` with the embedded
bounded conormal on the exact physical domain. -/
theorem shiftedInverse_eq_operator
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K)
    (hK : Injective K) (hT : Injective T) (hsurj : Surjective T) :
    CompactResolverOperator.shiftedInverse K =
      EmbeddedSteklovGraph.operator emb (conormal emb T hT hsurj) hemb := by
  apply LinearPMap.ext
  · rw [CompactResolverOperator.shiftedInverse_domain]
    exact RobinResponseDomainCriterion.range_eq_iff_surjective
      emb T K hemb hfactor |>.mpr hsurj
  · intro x hx hg
    have hg0 := hg
    obtain ⟨v, hv⟩ := hg0
    let E : H ≃L[ℝ] V := liftEquiv T hT hsurj
    let rho : H := E.symm v
    have hTrho : T rho = v := by
      change E rho = v
      exact E.apply_symm_apply v
    have hKrho : K rho = x := by
      calc
        K rho = emb (T rho) := (DFunLike.congr_fun hfactor rho).symm
        _ = emb v := congrArg emb hTrho
        _ = x := hv
    have hleft : (⟨x, hx⟩ : (CompactResolverOperator.shiftedInverse K).domain) =
        CompactResolverOperator.resolverValue K rho :=
      Subtype.ext hKrho.symm
    have hcanonical : emb v ∈
        (EmbeddedSteklovGraph.operator emb (conormal emb T hT hsurj) hemb).domain :=
      ⟨v, rfl⟩
    have hright : (⟨x, hg⟩ :
        (EmbeddedSteklovGraph.operator emb
          (conormal emb T hT hsurj) hemb).domain) =
        ⟨emb v, hcanonical⟩ :=
      Subtype.ext hv.symm
    rw [hleft, hright,
      CompactResolverOperator.shiftedInverse_apply_resolver K hK,
      EmbeddedSteklovGraph.apply_emb]
    change rho - K rho = E.symm v - emb v
    rw [show K rho = emb v by exact hKrho.trans hv.symm]

/-- The shifted inverse acts on every physical datum by the canonical
bounded conormal `T⁻¹ - emb`. -/
theorem shiftedInverse_emb_eq_conormal
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K)
    (hK : Injective K) (hT : Injective T) (hsurj : Surjective T)
    (v : V) :
    CompactResolverOperator.shiftedInverse K
        ⟨emb v, emb_mem_shiftedInverse_domain emb T K hemb hfactor hsurj v⟩ =
      conormal emb T hT hsurj v := by
  let E : H ≃L[ℝ] V := liftEquiv T hT hsurj
  have hTE : T (E.symm v) = v := by
    change E (E.symm v) = v
    exact E.apply_symm_apply v
  have hresponse : K (E.symm v) = emb v := by
    calc
      K (E.symm v) = emb (T (E.symm v)) :=
        (DFunLike.congr_fun hfactor (E.symm v)).symm
      _ = emb v := congrArg emb hTE
  have hx :
      (⟨emb v, emb_mem_shiftedInverse_domain emb T K hemb hfactor hsurj v⟩ :
        (CompactResolverOperator.shiftedInverse K).domain) =
        CompactResolverOperator.resolverValue K (E.symm v) := by
    apply Subtype.ext
    exact hresponse.symm
  rw [hx, CompactResolverOperator.shiftedInverse_apply_resolver K hK,
    hresponse]
  rfl


/-- Every dense compatible physical subspace is a graph core of the shifted
inverse once the factorizing lift is bijective. -/
theorem shiftedInverse_hasCore_of_dense
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K)
    (hK : Injective K) (hT : Injective T) (hsurj : Surjective T)
    (hclosed : (CompactResolverOperator.shiftedInverse K).IsClosed)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (embB : B →L[ℝ] H) (hembB : Injective embB)
    (i : B →L[ℝ] V) (hi : DenseRange i)
    (hvalue : ∀ b, embB b = emb (i b)) :
    (CompactResolverOperator.shiftedInverse K).HasCore
      (LinearMap.range embB.toLinearMap) := by
  let N := conormal emb T hT hsurj
  have heq := shiftedInverse_eq_operator emb T K hemb hfactor hK hT hsurj
  have hopclosed : (EmbeddedSteklovGraph.operator emb N hemb).IsClosed := by
    rw [← heq]
    exact hclosed
  have h := EmbeddedSteklovGraph.closure_eq_of_dense
    emb N hemb embB (N.comp i) hembB i hi hvalue (fun _ ↦ rfl) hopclosed
  rw [heq]
  exact h.2.2

end SteklovLean.RobinResponseGraphCore

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RobinResponseGraphCore.shiftedInverse_eq_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseGraphCore.shiftedInverse_eq_operator

/-- info: 'SteklovLean.RobinResponseGraphCore.shiftedInverse_emb_eq_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseGraphCore.shiftedInverse_emb_eq_conormal

/-- info: 'SteklovLean.RobinResponseGraphCore.conormal_unique_of_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseGraphCore.conormal_unique_of_response

/-- info: 'SteklovLean.RobinResponseGraphCore.shiftedInverse_hasCore_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseGraphCore.shiftedInverse_hasCore_of_dense
