module
public import SteklovLean.ConformalNormalizationFamily
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalLagrangianDictionary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem affine_end_parameters
    (Q : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hQ : Q.IsSymmetric)
    (V : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (hV : IsIsotropic omega V) (htrans : Disjoint Q.graph V) :
    ∃ F : AffineSubspace ℝ (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι),
      (F : Set (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)).Nonempty ∧
      (∀ B, B ∈ F ↔ B.IsSymmetric ∧ V ≤ normalization Q B) ∧
      Module.finrank ℝ F.direction =
        (Fintype.card ι - Module.finrank ℝ V) * (Fintype.card ι - Module.finrank ℝ V + 1) / 2 ∧
      (∀ W : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
        (IsCompl Q.graph W ∧ IsLagrangian omega W ∧ V ≤ W) ↔
          ∃! B, B ∈ F ∧ W = normalization Q B) := by
  obtain ⟨A,hA,hmem,hdim,_⟩ := ConformalNormalizationFamily.normalization_affineFamily Q hQ V hV htrans
  let e : Matrix ι ι ℝ ≃ₗ[ℝ] (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := Matrix.toEuclideanLin
  let F := A.map e.toAffineMap
  have hFmem (B) : B ∈ F ↔ B.IsSymmetric ∧ V ≤ normalization Q B := by
    constructor
    · rintro ⟨M,hM,rfl⟩
      obtain ⟨hs,hv⟩ := (hmem M).mp hM
      exact ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hs),hv⟩
    · rintro ⟨hs,hv⟩
      refine ⟨e.symm B,?_,e.apply_symm_apply B⟩
      apply (hmem _).mpr
      have hs' : (e.symm B).toEuclideanLin.IsSymmetric := by
        change (e (e.symm B)).IsSymmetric
        rw [e.apply_symm_apply]
        exact hs
      exact ⟨Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hs'),by
        change V ≤ normalization Q (e (e.symm B))
        rwa [e.apply_symm_apply]⟩
  refine ⟨F,?_,hFmem,?_,?_⟩
  · obtain ⟨M,hM⟩ := hA
    exact ⟨e M,AffineSubspace.mem_map_of_mem e.toAffineMap hM⟩
  · change Module.finrank ℝ (A.map e.toAffineMap).direction = _
    rw [AffineSubspace.map_direction]
    exact (LinearEquiv.finrank_map_eq e A.direction).trans hdim
  · intro W
    constructor
    · rintro ⟨hc,hl,hv⟩
      obtain ⟨B,⟨hs,he⟩,huniq⟩ := (lagrangian_dictionary Q hQ W).mp ⟨hc,hl⟩
      refine ⟨B,⟨(hFmem B).mpr ⟨hs,he ▸ hv⟩,he⟩,?_⟩
      intro B' hB'
      exact huniq B' ⟨((hFmem B').mp hB'.1).1,hB'.2⟩
    · rintro ⟨B,⟨hB,rfl⟩,_⟩
      obtain ⟨hs,hv⟩ := (hFmem B).mp hB
      exact ⟨normalization_isCompl Q B,(normalization_isLagrangian_iff Q B hQ).mpr hs,hv⟩
end Palomar.Paper1.BridgeV2
