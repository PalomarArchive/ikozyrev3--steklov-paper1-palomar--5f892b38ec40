module

public import SteklovLean.ConformalSymmetricExtension

@[expose] public section

/-!
# Symmetric extension lemma in the paper's matrix formulation

The affine subspace constructed here contains exactly the real symmetric
matrices whose restriction to the prescribed subspace is the given map.
Its nonemptiness and affine dimension are proved from the symmetry condition
on that restriction, including the zero-dimensional cases.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalSymmetricExtension

variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixExtensions (Y : Submodule ℝ (EuclideanSpace ℝ I))
    (T : Y →ₗ[ℝ] EuclideanSpace ℝ I) : AffineSubspace ℝ (Matrix I I ℝ) :=
  (extensions Y T).map Matrix.toEuclideanLin.symm.toLinearMap.toAffineMap

theorem matrixExtensions_nonempty (Y : Submodule ℝ (EuclideanSpace ℝ I))
    (T : Y →ₗ[ℝ] EuclideanSpace ℝ I) :
    (matrixExtensions Y T : Set (Matrix I I ℝ)).Nonempty := by
  obtain ⟨M, hM⟩ := extensions_nonempty Y T
  exact ⟨Matrix.toEuclideanLin.symm M, ⟨M, hM, rfl⟩⟩

theorem mem_matrixExtensions (Y : Submodule ℝ (EuclideanSpace ℝ I))
    (T : Y →ₗ[ℝ] EuclideanSpace ℝ I)
    (hT : ∀ y z : Y, inner ℝ (T y) (z : EuclideanSpace ℝ I) =
      inner ℝ (y : EuclideanSpace ℝ I) (T z)) (M : Matrix I I ℝ) :
    M ∈ matrixExtensions Y T ↔ M.IsSymm ∧
      ∀ y : Y, M.toEuclideanLin (y : EuclideanSpace ℝ I) = T y := by
  have hm : M ∈ matrixExtensions Y T ↔ M.toEuclideanLin ∈ extensions Y T := by
    change (∃ L ∈ extensions Y T, Matrix.toEuclideanLin.symm L = M) ↔ _
    constructor
    · rintro ⟨L, hL, hM⟩
      have he := congrArg Matrix.toEuclideanLin hM
      rw [LinearEquiv.apply_symm_apply] at he
      exact he ▸ hL
    · intro hM
      exact ⟨M.toEuclideanLin, hM, LinearEquiv.symm_apply_apply _ _⟩
  rw [hm, mem_extensions Y T hT]
  simp only [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.isHermitian_iff_isSymm]

theorem matrixExtensions_finrank_direction (Y : Submodule ℝ (EuclideanSpace ℝ I))
    (T : Y →ₗ[ℝ] EuclideanSpace ℝ I) :
    Module.finrank ℝ (matrixExtensions Y T).direction =
      (Fintype.card I - Module.finrank ℝ Y) * (Fintype.card I - Module.finrank ℝ Y + 1) / 2 := by
  rw [matrixExtensions, AffineSubspace.map_direction]
  change Module.finrank ℝ ((extensions Y T).direction.map Matrix.toEuclideanLin.symm.toLinearMap) = _
  rw [Matrix.toEuclideanLin.symm.finrank_map_eq, extensions_finrank_direction]
  simp only [finrank_euclideanSpace]

/-- The symmetric-extension lemma of the conformal paper (lines 453–455):
the complete solution set is a nonempty affine space of the stated dimension. -/
theorem symmetric_extension_affineSpace (Y : Submodule ℝ (EuclideanSpace ℝ I))
    (T : Y →ₗ[ℝ] EuclideanSpace ℝ I)
    (hT : ∀ y z : Y, inner ℝ (T y) (z : EuclideanSpace ℝ I) =
      inner ℝ (y : EuclideanSpace ℝ I) (T z)) :
    ∃ A : AffineSubspace ℝ (Matrix I I ℝ), (A : Set (Matrix I I ℝ)).Nonempty ∧
      (∀ M : Matrix I I ℝ, M ∈ A ↔ M.IsSymm ∧
        ∀ y : Y, M.toEuclideanLin (y : EuclideanSpace ℝ I) = T y) ∧
      Module.finrank ℝ A.direction =
        (Fintype.card I - Module.finrank ℝ Y) * (Fintype.card I - Module.finrank ℝ Y + 1) / 2 :=
  ⟨matrixExtensions Y T, matrixExtensions_nonempty Y T, mem_matrixExtensions Y T hT,
    matrixExtensions_finrank_direction Y T⟩

end SteklovLean.ConformalSymmetricExtension

/-- info: 'SteklovLean.ConformalSymmetricExtension.symmetric_extension_affineSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSymmetricExtension.symmetric_extension_affineSpace
