module

public import SteklovLean.AdjointTraceCore
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-! # Extending a Robin comparison from a dense core to its original domain
The extension uses the existing domain topology and the bounded correction.
The resulting left inverse does not assert regularity of arbitrary loads.
-/
noncomputable section
set_option autoImplicit false
open Function Set
namespace SteklovLean.AdjointTraceDomainComparison

variable {B V R H : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The original dense domain has an actual energy lift, extending the
same lift on the core and retaining positivity and the energy identity. -/
theorem exists_extension (β : R →L[ℝ] H) (emb : V →L[ℝ] H)
    (i : B →L[ℝ] V) (hdense : DenseRange i)
    (S : V →L[ℝ] H) (T : H →L[ℝ] H) (A : B →L[ℝ] H) (Z : B →L[ℝ] R)
    (hcorrection : ∀ x, T (emb (i x)) = S (i x) - A x)
    (htrace : ∀ x, β (Z x) = emb (i x))
    (hsolution : ∀ x, Z x = β.adjoint (A x + emb (i x)))
    (hpositive : ∀ x, 0 ≤ inner ℝ (A x) (emb (i x))) :
    let C := S - T.comp emb
    ∃ J : V →L[ℝ] R,
      (∀ x, J (i x) = Z x) ∧
      (∀ v, β (J v) = emb v) ∧
      (∀ v, J v = β.adjoint (C v + emb v)) ∧
      (∀ v u, inner ℝ (C v) (emb u) + inner ℝ (emb v) (emb u) = inner ℝ (J v) (J u)) ∧
      (∀ v, 0 ≤ inner ℝ (C v) (emb v)) := by
  intro C
  let J := β.adjoint.comp (C + emb)
  have hC (x : B) : C (i x) = A x := by
    change S (i x) - T (emb (i x)) = A x
    rw [hcorrection]
    abel
  have hJ (x : B) : J (i x) = Z x := by
    change β.adjoint (C (i x) + emb (i x)) = Z x
    rw [hC]
    exact (hsolution x).symm
  have ht : ∀ v, β (J v) = emb v := by
    have he := hdense.equalizer (β.continuous.comp J.continuous) emb.continuous
      (funext fun x ↦ (congrArg β (hJ x)).trans (htrace x))
    exact congrFun he
  refine ⟨J,hJ,ht,fun _ ↦ rfl,?_,?_⟩
  · exact AdjointTraceCore.energy_pairing β emb C J ht (fun _ ↦ rfl)
  · intro v
    refine hdense.induction_on v
      (isClosed_le continuous_const (C.continuous.inner emb.continuous)) ?_
    intro x
    rw [hC]
    exact hpositive x

/-- A dense physical trace on the original domain forces the Robin
response to be injective with dense range. It need not map into that domain. -/
theorem response_injective_dense (β : R →L[ℝ] H) (emb : V →L[ℝ] H)
    (J : V →L[ℝ] R) (hdense : DenseRange emb)
    (htrace : ∀ v, β (J v) = emb v) :
    Injective (β.comp β.adjoint) ∧ DenseRange (β.comp β.adjoint) := by
  have hu : Injective β.adjoint := by
    intro x y h
    apply hdense.eq_of_inner_left ℝ
    intro v
    rw [← htrace, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left,h]
  have hK : Injective (β.comp β.adjoint) := β.self_comp_adjoint_injective_iff.mpr hu
  refine ⟨hK,?_⟩
  change Dense ((β.comp β.adjoint).range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range]
  simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint] using
    (LinearMap.ker_eq_bot.mpr hK)

/-- Once the same response is a left inverse on the original domain,
surjectivity is exactly its still separate regularity into that domain. -/
theorem regularity_iff_surjective (K : H →L[ℝ] H) (emb D : V →L[ℝ] H)
    (hK : Injective K) (hleft : ∀ v, K (D v) = emb v) :
    (∀ ρ : H, ∃ v : V, emb v = K ρ) ↔ Surjective D := by
  constructor
  · intro h ρ
    obtain ⟨v,hv⟩ := h ρ
    exact ⟨v,hK ((hleft v).trans hv)⟩
  · intro h ρ
    obtain ⟨v,rfl⟩ := h ρ
    exact ⟨v,(hleft v).symm⟩

end SteklovLean.AdjointTraceDomainComparison

/-- info: 'SteklovLean.AdjointTraceDomainComparison.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdjointTraceDomainComparison.exists_extension

/-- info: 'SteklovLean.AdjointTraceDomainComparison.response_injective_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdjointTraceDomainComparison.response_injective_dense

/-- info: 'SteklovLean.AdjointTraceDomainComparison.regularity_iff_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdjointTraceDomainComparison.regularity_iff_surjective
