module

public import SteklovLean.ConformalKreinClassification
public import Mathlib.Analysis.Matrix.Hermitian

@[expose] public section

/-!
# The conformal Krein formula in finite matrix coordinates

This specializes the basis-free classification to any finite index type `I`.
The transpose coordinates are the actual Hilbert inner products with the
modes, and symmetry means `Matrix.IsSymm` for a real `I × I` matrix.
There is no fixed number of ends or fixed pole order in this algebraic result.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalKreinClassification

variable {B H I : Type*}
variable [AddCommGroup B] [Module ℝ B]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [Fintype I]

/-- The abstract transpose has exactly the coordinates used in the article. -/
theorem coreTranspose_coordinate (a : B →ₗ[ℝ] H) (Ψ : EuclideanSpace ℝ I →L[ℝ] H)
    (f : B) (i : I) :
    coreTranspose a Ψ f i = inner ℝ (a f) (Ψ (EuclideanSpace.basisFun I ℝ i)) := by
  simpa only [coreTranspose_apply, EuclideanSpace.inner_basisFun_real] using
    Ψ.adjoint_inner_left (EuclideanSpace.basisFun I ℝ i) (a f)

variable [DecidableEq I]

/-- Symmetric selections correspond to unique real symmetric matrices on the
full finite index set, without a continuity assumption on the selection. -/
theorem symmetric_iff_existsUnique_matrix
    (a : B →ₗ[ℝ] H) (Ψ : EuclideanSpace ℝ I →L[ℝ] H)
    (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a)
    (G : B →ₗ[ℝ] EuclideanSpace ℝ I) :
    (∀ f g, inner ℝ (Ψ (G f)) (a g) = inner ℝ (a f) (Ψ (G g))) ↔
      ∃! M : Matrix I I ℝ, M.IsSymm ∧
        G = M.toEuclideanLin.comp (coreTranspose a Ψ) := by
  constructor
  · intro hsym
    obtain ⟨L, ⟨hL, hG⟩, huniq⟩ :=
      (symmetric_iff_existsUnique_factor a Ψ hΨ hcore G).mp hsym
    refine ⟨Matrix.toEuclideanLin.symm L, ⟨?_, ?_⟩, ?_⟩
    · rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
      simpa only [LinearEquiv.apply_symm_apply] using hL
    · simpa only [LinearEquiv.apply_symm_apply] using hG
    · intro M hM
      apply Matrix.toEuclideanLin.injective
      rw [LinearEquiv.apply_symm_apply]
      apply huniq
      exact ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hM.1), hM.2⟩
  · rintro ⟨M, ⟨hM, hG⟩, _⟩ f g
    have hL : M.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)
    rw [← Ψ.adjoint_inner_right, ← Ψ.adjoint_inner_left]
    simpa only [hG, LinearMap.comp_apply, coreTranspose_apply] using
      hL (coreTranspose a Ψ f) (coreTranspose a Ψ g)

/-- The literal affine formula `S = S₀ + Ψ M Ψᵀ` for a symmetric core reference map. -/
theorem affine_symmetric_iff_existsUnique_matrix
    (a S₀ : B →ₗ[ℝ] H) (Ψ : EuclideanSpace ℝ I →L[ℝ] H)
    (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a)
    (hS₀ : ∀ f g, inner ℝ (S₀ f) (a g) = inner ℝ (a f) (S₀ g))
    (G : B →ₗ[ℝ] EuclideanSpace ℝ I) :
    (∀ f g, inner ℝ (S₀ f + Ψ (G f)) (a g) = inner ℝ (a f) (S₀ g + Ψ (G g))) ↔
      ∃! M : Matrix I I ℝ, M.IsSymm ∧
        G = M.toEuclideanLin.comp (coreTranspose a Ψ) := by
  rw [← symmetric_iff_existsUnique_matrix a Ψ hΨ hcore G]
  simp only [inner_add_left, inner_add_right, hS₀, add_right_inj]

end SteklovLean.ConformalKreinClassification

/-- info: 'SteklovLean.ConformalKreinClassification.coreTranspose_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKreinClassification.coreTranspose_coordinate

/-- info: 'SteklovLean.ConformalKreinClassification.affine_symmetric_iff_existsUnique_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKreinClassification.affine_symmetric_iff_existsUnique_matrix
