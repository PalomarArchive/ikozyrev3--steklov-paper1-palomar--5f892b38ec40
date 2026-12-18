module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Data.Sym.Card

@[expose] public section

/-!
# Dimension of the symmetric coefficient space

Symmetric real matrices are identified with functions on unordered pairs,
including diagonal pairs. This gives the dimension `n * (n+1) / 2` without
assuming a basis or a dimension formula for the symmetric subspace itself.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalSymmetricDimension

/-- Real symmetric matrices, as a genuine linear subspace. -/
def symmetricMatrices (I : Type*) : Submodule ℝ (Matrix I I ℝ) where
  carrier := {M | M.IsSymm}
  zero_mem' := by simp [Matrix.IsSymm]
  add_mem' {M N} hM hN := by
    change (M + N).transpose = M + N
    rw [Matrix.transpose_add, show M.transpose = M from hM, show N.transpose = N from hN]
  smul_mem' r M hM := by
    change (r • M).transpose = r • M
    rw [Matrix.transpose_smul, show M.transpose = M from hM]

/-- The independent entries are indexed by unordered pairs with repetition. -/
def symmetricMatrixEntries (I : Type*) : symmetricMatrices I ≃ₗ[ℝ] (Sym2 I → ℝ) where
  toFun M := Sym2.lift ⟨(M : Matrix I I ℝ), fun i j => M.property.apply j i⟩
  invFun f := ⟨fun i j => f (Sym2.mk i j), Matrix.IsSymm.ext
    (fun i j => congrArg f Sym2.eq_swap)⟩
  left_inv M := Subtype.ext (by funext i j; rfl)
  right_inv f := funext (Sym2.ind (fun i j => rfl))
  map_add' M N := funext (Sym2.ind (fun i j => rfl))
  map_smul' r M := funext (Sym2.ind (fun i j => rfl))

theorem finrank_symmetricMatrices (I : Type*) [Fintype I] :
    Module.finrank ℝ (symmetricMatrices I) = Fintype.card I * (Fintype.card I + 1) / 2 := by
  classical
  rw [(symmetricMatrixEntries I).finrank_eq, Module.finrank_pi, Sym2.card, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel, Nat.mul_comm]

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetric endomorphisms, with the inherited linear-space structure. -/
def symmetricMaps : Submodule ℝ (E →ₗ[ℝ] E) where
  carrier := {M | M.IsSymmetric}
  zero_mem' := LinearMap.IsSymmetric.zero
  add_mem' hM hN := hM.add hN
  smul_mem' r M hM := hM.smul (by simp)

variable {E}

/-- An orthonormal basis transports symmetric operators to ordinary symmetric matrices. -/
def symmetricMatrixEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) : symmetricMaps E ≃ₗ[ℝ] symmetricMatrices I where
  toFun M := ⟨LinearMap.toMatrix b.toBasis b.toBasis M,
    Matrix.isHermitian_iff_isSymm.mp ((LinearMap.isHermitian_toMatrix_iff b).mpr M.property)⟩
  invFun A := ⟨Matrix.toLin b.toBasis b.toBasis A,
    (Matrix.isSymmetric_toLin_iff b).mpr (Matrix.isHermitian_iff_isSymm.mpr A.property)⟩
  left_inv M := Subtype.ext (Matrix.toLin_toMatrix _ _ (M : E →ₗ[ℝ] E))
  right_inv A := Subtype.ext (LinearMap.toMatrix_toLin _ _ (A : Matrix I I ℝ))
  map_add' M N := Subtype.ext (map_add (LinearMap.toMatrix b.toBasis b.toBasis) M.val N.val)
  map_smul' r M := Subtype.ext (map_smul (LinearMap.toMatrix b.toBasis b.toBasis) r M.val)

theorem finrank_symmetricMaps [FiniteDimensional ℝ E] :
    Module.finrank ℝ (symmetricMaps E) =
      Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 := by
  classical
  rw [(symmetricMatrixEquiv (stdOrthonormalBasis ℝ E)).finrank_eq, finrank_symmetricMatrices]
  simp

end SteklovLean.ConformalSymmetricDimension

/-- info: 'SteklovLean.ConformalSymmetricDimension.finrank_symmetricMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSymmetricDimension.finrank_symmetricMaps
