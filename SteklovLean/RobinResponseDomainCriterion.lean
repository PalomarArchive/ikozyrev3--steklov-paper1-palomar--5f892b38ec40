module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# Exact range criterion for a regularizing response

If a boundary response `K : H → H` factors through a physical domain `V`
as `K = emb ∘ T`, with injective physical inclusion `emb : V → H`, then its
range equals the physical domain exactly when the lift `T : H → V` is onto.

This isolates the remaining analytic input in the intrinsic Robin construction:
the already constructed `L² → H¹` lift has the correct physical reading, so
identifying `domain (K⁻¹ - I)` with physical `H¹` is precisely its surjectivity.
-/

noncomputable section

set_option autoImplicit false

open Function

namespace SteklovLean.RobinResponseDomainCriterion

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A response factorization through an injective physical inclusion has exact
physical range if and only if its regularizing lift is surjective. -/
theorem range_eq_iff_surjective
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K) :
    LinearMap.range K.toLinearMap = LinearMap.range emb.toLinearMap ↔
      Surjective T := by
  constructor
  · intro hrange v
    have hv : emb v ∈ LinearMap.range K.toLinearMap := by
      rw [hrange]
      exact ⟨v, rfl⟩
    obtain ⟨ρ, hρ⟩ := hv
    refine ⟨ρ, hemb ?_⟩
    exact (DFunLike.congr_fun hfactor ρ).trans hρ
  · intro hT
    apply le_antisymm
    · rintro _ ⟨ρ, rfl⟩
      refine ⟨T ρ, ?_⟩
      exact DFunLike.congr_fun hfactor ρ
    · rintro _ ⟨v, rfl⟩
      obtain ⟨ρ, rfl⟩ := hT v
      refine ⟨ρ, ?_⟩
      exact (DFunLike.congr_fun hfactor ρ).symm

/-- A bounded physical load operator satisfying the Robin identity supplies
the reverse range inclusion directly. -/
theorem range_eq_of_load
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hfactor : emb.comp T = K) (D : V →L[ℝ] H)
    (hload : ∀ v, K (D v) = emb v) :
    LinearMap.range K.toLinearMap = LinearMap.range emb.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨ρ, rfl⟩
    refine ⟨T ρ, ?_⟩
    exact DFunLike.congr_fun hfactor ρ
  · rintro _ ⟨v, rfl⟩
    exact ⟨D v, hload v⟩

/-- Under the same factorization, a physical load satisfying the Robin
identity makes the regularizing lift onto. -/
theorem surjective_of_load
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K)
    (D : V →L[ℝ] H) (hload : ∀ v, K (D v) = emb v) :
    Surjective T :=
  (range_eq_iff_surjective emb T K hemb hfactor).mp
    (range_eq_of_load emb T K hfactor D hload)

/-- The physical Robin load associated with a candidate conormal operator. -/
def robinLoad (emb : V →L[ℝ] H) (N : V →L[ℝ] H) : V →L[ℝ] H :=
  N + emb

/-- If response traces are dense in the physical domain and a bounded
conormal satisfies `N(Tρ) = ρ - Kρ` there, then `N + emb` is a genuine
right inverse of the regularizing lift.  Continuity extends the identity
from response traces to the whole physical domain. -/
theorem robinLoad_rightInverse_of_dense
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hfactor : emb.comp T = K) (N : V →L[ℝ] H)
    (hdense : DenseRange T) (hconormal : ∀ ρ, N (T ρ) = ρ - K ρ) :
    RightInverse (robinLoad emb N) T := by
  let D := robinLoad emb N
  have hcore (ρ : H) : T (D (T ρ)) = T ρ := by
    have hemb : emb (T ρ) = K ρ := DFunLike.congr_fun hfactor ρ
    have hD : D (T ρ) = ρ := by
      change N (T ρ) + emb (T ρ) = ρ
      rw [hconormal, hemb]
      abel
    rw [hD]
  have heq := hdense.equalizer (T.continuous.comp D.continuous) continuous_id
    (funext hcore)
  exact congrFun heq

/-- The same dense-core conormal identity gives the physical Robin response
equation `K (N v + emb v) = emb v` on the whole physical space. -/
theorem response_robinLoad_eq_of_dense
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hfactor : emb.comp T = K) (N : V →L[ℝ] H)
    (hdense : DenseRange T) (hconormal : ∀ ρ, N (T ρ) = ρ - K ρ)
    (v : V) :
    K (N v + emb v) = emb v := by
  have hright := robinLoad_rightInverse_of_dense
    emb T K hfactor N hdense hconormal v
  calc
    K (N v + emb v) = emb (T (robinLoad emb N v)) := by
      change K (robinLoad emb N v) = _
      exact (DFunLike.congr_fun hfactor (robinLoad emb N v)).symm
    _ = emb v := congrArg emb hright

/-- A bounded conormal identity on an `H¹`-dense response core makes the
regularizing lift surjective. -/
theorem surjective_of_dense_conormal
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hfactor : emb.comp T = K) (N : V →L[ℝ] H)
    (hdense : DenseRange T) (hconormal : ∀ ρ, N (T ρ) = ρ - K ρ) :
    Surjective T :=
  (robinLoad_rightInverse_of_dense emb T K hfactor N hdense hconormal).surjective

/-- Consequently, the response range equals the physical domain. -/
theorem range_eq_of_dense_conormal
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K) (N : V →L[ℝ] H)
    (hdense : DenseRange T) (hconormal : ∀ ρ, N (T ρ) = ρ - K ρ) :
    LinearMap.range K.toLinearMap = LinearMap.range emb.toLinearMap :=
  (range_eq_iff_surjective emb T K hemb hfactor).mpr
    (surjective_of_dense_conormal emb T K hfactor N hdense hconormal)

/-- The canonical bounded conormal obtained by extending `ρ ↦ ρ - Kρ`
from the dense response core. -/
noncomputable def conormalExtension [CompleteSpace H]
    (T : H →L[ℝ] V) (K : H →L[ℝ] H) (_hdense : DenseRange T)
    (C : ℝ) (_hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ C * ‖T ρ‖) : V →L[ℝ] H :=
  ((ContinuousLinearMap.id ℝ H - K).toLinearMap).extendOfNorm T.toLinearMap

/-- The canonical extension has the required conormal value on every
response trace. -/
theorem conormalExtension_apply [CompleteSpace H]
    (T : H →L[ℝ] V) (K : H →L[ℝ] H) (hdense : DenseRange T)
    (C : ℝ) (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ C * ‖T ρ‖) (ρ : H) :
    conormalExtension T K hdense C hbound (T ρ) = ρ - K ρ := by
  exact LinearMap.extendOfNorm_eq hdense ⟨C, hbound⟩ ρ

/-- A dense physical response core plus the reverse conormal estimate imply
surjectivity of the regularizing lift. -/
theorem surjective_of_inverse_estimate [CompleteSpace H]
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hfactor : emb.comp T = K) (hdense : DenseRange T)
    (C : ℝ) (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ C * ‖T ρ‖) :
    Surjective T :=
  surjective_of_dense_conormal emb T K hfactor
    (conormalExtension T K hdense C hbound) hdense
    (conormalExtension_apply T K hdense C hbound)

/-- Under the same two analytic inputs, the response range is exactly the
physical domain. -/
theorem range_eq_of_inverse_estimate [CompleteSpace H]
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hemb : Injective emb) (hfactor : emb.comp T = K) (hdense : DenseRange T)
    (C : ℝ) (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ C * ‖T ρ‖) :
    LinearMap.range K.toLinearMap = LinearMap.range emb.toLinearMap :=
  (range_eq_iff_surjective emb T K hemb hfactor).mpr
    (surjective_of_inverse_estimate emb T K hfactor hdense C hbound)

end SteklovLean.RobinResponseDomainCriterion

/-- info: 'SteklovLean.RobinResponseDomainCriterion.range_eq_iff_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.range_eq_iff_surjective

/-- info: 'SteklovLean.RobinResponseDomainCriterion.range_eq_of_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.range_eq_of_load

/-- info: 'SteklovLean.RobinResponseDomainCriterion.surjective_of_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.surjective_of_load

/-- info: 'SteklovLean.RobinResponseDomainCriterion.robinLoad_rightInverse_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.robinLoad_rightInverse_of_dense

/-- info: 'SteklovLean.RobinResponseDomainCriterion.response_robinLoad_eq_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.response_robinLoad_eq_of_dense

/-- info: 'SteklovLean.RobinResponseDomainCriterion.surjective_of_dense_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.surjective_of_dense_conormal

/-- info: 'SteklovLean.RobinResponseDomainCriterion.range_eq_of_dense_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.range_eq_of_dense_conormal

/-- info: 'SteklovLean.RobinResponseDomainCriterion.conormalExtension_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.conormalExtension_apply

/-- info: 'SteklovLean.RobinResponseDomainCriterion.surjective_of_inverse_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.surjective_of_inverse_estimate

/-- info: 'SteklovLean.RobinResponseDomainCriterion.range_eq_of_inverse_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinResponseDomainCriterion.range_eq_of_inverse_estimate
