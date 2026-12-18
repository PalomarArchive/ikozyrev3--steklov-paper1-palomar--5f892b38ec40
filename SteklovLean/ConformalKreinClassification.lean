module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Module.Projective

@[expose] public section

/-!
# The algebraic part of the conformal Krein classification

`B` is a real vector space of boundary data, `a : B →ₗ[ℝ] H` its reading in
the boundary Hilbert space, and `Ψ : E →L[ℝ] H` an injective family of modes
with finite-dimensional coefficient space. We require that these modes belong
to the boundary core. No topology on `B`, and in particular no continuity of
the initial coefficient selection `G : B →ₗ[ℝ] E`, is assumed.

Symmetry forces the unique factorization `G = M ∘ Ψ† ∘ a`, with `M`
symmetric. Consequently the correction extends to the bounded self-adjoint
operator `Ψ M Ψ†` on `H`.

These are algebraic theorems. Constructing the geometric modes, proving their
independence, and identifying `a` with the physical boundary reading remain
separate obligations of the conformal paper.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalKreinClassification

variable {B E H : Type*}
variable [AddCommGroup B] [Module ℝ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The transpose of the mode map, restricted to the boundary core. -/
def coreTranspose (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H) : B →ₗ[ℝ] E :=
  Ψ.adjoint.toLinearMap.comp a

@[simp]
theorem coreTranspose_apply (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H) (f : B) :
    coreTranspose a Ψ f = Ψ.adjoint (a f) := rfl

/-- Linear independence of the modes makes their Gram operator invertible. -/
theorem gram_bijective (Ψ : E →L[ℝ] H) (hΨ : Function.Injective Ψ) :
    Function.Bijective (Ψ.adjoint.comp Ψ) := by
  have hi : Function.Injective (Ψ.adjoint.comp Ψ) :=
    Ψ.adjoint_comp_self_injective_iff.mpr hΨ
  exact ⟨hi, LinearMap.surjective_of_injective (f := (Ψ.adjoint.comp Ψ).toLinearMap) hi⟩

/-- Surjectivity already holds on the core, because the modes themselves lie there. -/
theorem coreTranspose_surjective (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H)
    (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a) :
    Function.Surjective (coreTranspose a Ψ) := by
  intro v
  obtain ⟨w, hw⟩ := (gram_bijective Ψ hΨ).surjective v
  obtain ⟨f, hf⟩ := hcore (show Ψ w ∈ LinearMap.range Ψ.toLinearMap from ⟨w, rfl⟩)
  exact ⟨f, by simpa only [coreTranspose_apply, hf, ContinuousLinearMap.comp_apply] using hw⟩

/-- Symmetry kills the kernel of the transpose, without any continuity of `G`. -/
theorem selection_eq_zero_of_coreTranspose_eq_zero
    (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H)
    (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a)
    (G : B →ₗ[ℝ] E)
    (hsym : ∀ f g, inner ℝ (Ψ (G f)) (a g) = inner ℝ (a f) (Ψ (G g)))
    (f : B) (hf : coreTranspose a Ψ f = 0) : G f = 0 := by
  obtain ⟨g, hg⟩ := hcore
    (show Ψ (G f) ∈ LinearMap.range Ψ.toLinearMap from ⟨G f, rfl⟩)
  have hz : inner ℝ (Ψ (G f)) (Ψ (G f)) = 0 := by
    calc
      inner ℝ (Ψ (G f)) (Ψ (G f)) = inner ℝ (Ψ (G f)) (a g) := by rw [hg]
      _ = inner ℝ (a f) (Ψ (G g)) := hsym f g
      _ = inner ℝ (coreTranspose a Ψ f) (G g) := (Ψ.adjoint_inner_left _ _).symm
      _ = 0 := by rw [hf, inner_zero_left]
  apply hΨ
  simpa only [map_zero] using (inner_self_eq_zero.mp hz : Ψ (G f) = 0)

/-- The full finite-dimensional factorization, including its converse and uniqueness. -/
theorem symmetric_iff_existsUnique_factor
    (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H)
    (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a)
    (G : B →ₗ[ℝ] E) :
    (∀ f g, inner ℝ (Ψ (G f)) (a g) = inner ℝ (a f) (Ψ (G g))) ↔
      ∃! M : E →ₗ[ℝ] E, M.IsSymmetric ∧ G = M.comp (coreTranspose a Ψ) := by
  classical
  let t := coreTranspose a Ψ
  have ht : Function.Surjective t := coreTranspose_surjective a Ψ hΨ hcore
  constructor
  · intro hsym
    obtain ⟨q, hq⟩ := t.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
    have hq_apply (v : E) : t (q v) = v := congrArg (fun L : E →ₗ[ℝ] E => L v) hq
    let M : E →ₗ[ℝ] E := G.comp q
    have hG : G = M.comp t := by
      ext f
      have hz : t (f - q (t f)) = 0 := by rw [map_sub, hq_apply, sub_self]
      have hk := selection_eq_zero_of_coreTranspose_eq_zero a Ψ hΨ hcore G hsym _ hz
      exact sub_eq_zero.mp (by simpa only [map_sub, M, LinearMap.comp_apply] using hk)
    have hM : M.IsSymmetric := by
      intro v w
      have hs := hsym (q v) (q w)
      rw [← Ψ.adjoint_inner_right, ← Ψ.adjoint_inner_left] at hs
      change inner ℝ (G (q v)) (t (q w)) = inner ℝ (t (q v)) (G (q w)) at hs
      simpa only [hq_apply, M, LinearMap.comp_apply] using hs
    refine ⟨M, ⟨hM, hG⟩, ?_⟩
    intro M' hM'
    ext v
    obtain ⟨f, rfl⟩ := ht v
    have h := congrArg (fun L : B →ₗ[ℝ] E => L f) (hM'.2.symm.trans hG)
    exact h
  · rintro ⟨M, ⟨hM, hG⟩, _⟩ f g
    rw [← Ψ.adjoint_inner_right, ← Ψ.adjoint_inner_left]
    change inner ℝ (G f) (t g) = inner ℝ (t f) (G g)
    rw [hG]
    exact hM (t f) (t g)

/-- Adding any symmetric reference operator gives the affine Krein classification.
The reference operator is only defined on the core; it need not be bounded on `H`. -/
theorem affine_symmetric_iff_existsUnique_factor
    (a S₀ : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H)
    (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a)
    (hS₀ : ∀ f g, inner ℝ (S₀ f) (a g) = inner ℝ (a f) (S₀ g))
    (G : B →ₗ[ℝ] E) :
    (∀ f g, inner ℝ (S₀ f + Ψ (G f)) (a g) = inner ℝ (a f) (S₀ g + Ψ (G g))) ↔
      ∃! M : E →ₗ[ℝ] E, M.IsSymmetric ∧ G = M.comp (coreTranspose a Ψ) := by
  rw [← symmetric_iff_existsUnique_factor a Ψ hΨ hcore G]
  simp only [inner_add_left, inner_add_right, hS₀, add_right_inj]

/-- The bounded correction on the whole Hilbert space. -/
def perturbation (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) : H →L[ℝ] H :=
  Ψ.comp (M.toContinuousLinearMap.comp Ψ.adjoint)

@[simp]
theorem perturbation_apply (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (f : H) :
    perturbation Ψ M f = Ψ (M (Ψ.adjoint f)) := rfl

theorem perturbation_isSelfAdjoint (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E)
    (hM : M.IsSymmetric) : IsSelfAdjoint (perturbation Ψ M) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℝ (Ψ (M (Ψ.adjoint f))) g = inner ℝ f (Ψ (M (Ψ.adjoint g)))
  rw [← Ψ.adjoint_inner_right, ← Ψ.adjoint_inner_left]
  exact hM _ _

theorem perturbation_range_le (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) :
    LinearMap.range (perturbation Ψ M).toLinearMap ≤ LinearMap.range Ψ.toLinearMap := by
  rintro _ ⟨f, rfl⟩
  exact ⟨M (Ψ.adjoint f), rfl⟩

theorem perturbation_range_finiteDimensional (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) :
    FiniteDimensional ℝ (LinearMap.range (perturbation Ψ M).toLinearMap) :=
  Submodule.finiteDimensional_of_le (perturbation_range_le Ψ M)

theorem perturbation_rank_le (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) :
    Module.finrank ℝ (LinearMap.range (perturbation Ψ M).toLinearMap) ≤
      Module.finrank ℝ E :=
  (Submodule.finrank_mono (perturbation_range_le Ψ M)).trans Ψ.toLinearMap.finrank_range_le

/-- The quadratic form of the correction is the pullback of that of `M`. -/
theorem perturbation_inner_self (Ψ : E →L[ℝ] H) (M : E →ₗ[ℝ] E) (f : H) :
    inner ℝ (perturbation Ψ M f) f = inner ℝ (M (Ψ.adjoint f)) (Ψ.adjoint f) := by
  exact (Ψ.adjoint_inner_right _ _).symm

/-- The factorization yields an actual bounded extension of the original core correction. -/
theorem perturbation_agrees_on_core
    (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H) (G : B →ₗ[ℝ] E) (M : E →ₗ[ℝ] E)
    (hG : G = M.comp (coreTranspose a Ψ)) (f : B) :
    perturbation Ψ M (a f) = Ψ (G f) := by
  simp only [perturbation_apply, hG, LinearMap.comp_apply, coreTranspose_apply]

/-- On a dense core the extension forced by symmetry is unique. Neither `B` nor `G`
is assumed to carry any topology. -/
theorem existsUnique_bounded_extension
    (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H)
    (hdense : DenseRange a) (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a)
    (G : B →ₗ[ℝ] E)
    (hsym : ∀ f g, inner ℝ (Ψ (G f)) (a g) = inner ℝ (a f) (Ψ (G g))) :
    ∃! T : H →L[ℝ] H, IsSelfAdjoint T ∧
      (∀ f, T (a f) = Ψ (G f)) ∧
      LinearMap.range T.toLinearMap ≤ LinearMap.range Ψ.toLinearMap := by
  obtain ⟨M, ⟨hM, hG⟩, _⟩ := (symmetric_iff_existsUnique_factor a Ψ hΨ hcore G).mp hsym
  refine ⟨perturbation Ψ M,
    ⟨perturbation_isSelfAdjoint Ψ M hM,
      perturbation_agrees_on_core a Ψ G M hG, perturbation_range_le Ψ M⟩, ?_⟩
  intro T hT
  apply ContinuousLinearMap.ext
  apply congrFun (hdense.equalizer T.continuous (perturbation Ψ M).continuous ?_)
  funext f
  exact (hT.2.1 f).trans (perturbation_agrees_on_core a Ψ G M hG f).symm

end SteklovLean.ConformalKreinClassification

/-- info: 'SteklovLean.ConformalKreinClassification.gram_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKreinClassification.gram_bijective

/-- info: 'SteklovLean.ConformalKreinClassification.symmetric_iff_existsUnique_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKreinClassification.symmetric_iff_existsUnique_factor

/-- info: 'SteklovLean.ConformalKreinClassification.affine_symmetric_iff_existsUnique_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKreinClassification.affine_symmetric_iff_existsUnique_factor

/-- info: 'SteklovLean.ConformalKreinClassification.existsUnique_bounded_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKreinClassification.existsUnique_bounded_extension

/-- info: 'SteklovLean.ConformalKreinClassification.perturbation_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKreinClassification.perturbation_rank_le
