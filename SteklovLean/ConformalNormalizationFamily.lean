module

public import SteklovLean.ConformalLagrangianDictionary
public import SteklovLean.ConformalSymmetricExtensionMatrix

@[expose] public section

/-!
# The affine family of Lagrangian normalizations containing prescribed data

For an isotropic subspace `V` disjoint from `graph Q`, the scaled residual
map `-2π (d-Qc)` is injective on `V`. Its image `Y` has dimension `dim V`,
and the growing coordinates define a symmetric map `T : Y → E`.
The condition `V ≤ L_M` is exactly `M|Y = T`, so the already proved
symmetric-extension lemma gives all normalizations and their exact dimension.

These are coefficient-space theorems. Physical coordinate functions must
still be shown to supply isotropic, transverse data through Green's identity.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalNormalizationFamily

open ConformalLagrangianDictionary ConformalSymmetricExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coefficient on which the Krein parameter acts. -/
def constraintReading (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E)) : V →ₗ[ℝ] E :=
  ((-(2 * Real.pi)) • residual Q).comp V.subtype

@[simp] theorem constraintReading_apply (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E)) (v : V) :
    constraintReading Q V v = (-(2 * Real.pi)) • residual Q (v : E × E) := rfl

def constraintSpace (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E)) : Submodule ℝ E :=
  LinearMap.range (constraintReading Q V)

/-- Transversality proves injectivity; it is not supplied as an extra hypothesis. -/
theorem constraintReading_injective (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E))
    (htrans : Disjoint Q.graph V) : Function.Injective (constraintReading Q V) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  apply Subtype.ext
  have hk : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hz : residual Q (v : E × E) = 0 :=
    (smul_eq_zero.mp (show (-(2 * Real.pi)) • residual Q (v : E × E) = 0 from hv)).resolve_left hk
  exact Submodule.disjoint_def.mp htrans _ ((residual_eq_zero_iff Q _).mp hz) v.property

def constraintEquiv (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E))
    (htrans : Disjoint Q.graph V) : V ≃ₗ[ℝ] constraintSpace Q V :=
  LinearEquiv.ofInjective (constraintReading Q V) (constraintReading_injective Q V htrans)

@[simp] theorem coe_constraintEquiv (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E))
    (htrans : Disjoint Q.graph V) (v : V) :
    (constraintEquiv Q V htrans v : E) = constraintReading Q V v := rfl

/-- The growing coefficient is recovered from the scaled residual on `V`. -/
def constraintMap (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E))
    (htrans : Disjoint Q.graph V) : constraintSpace Q V →ₗ[ℝ] E :=
  ((LinearMap.fst ℝ E E).comp V.subtype).comp (constraintEquiv Q V htrans).symm.toLinearMap

@[simp] theorem constraintMap_apply_equiv (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E))
    (htrans : Disjoint Q.graph V) (v : V) :
    constraintMap Q V htrans (constraintEquiv Q V htrans v) = (v : E × E).1 := by
  simp only [constraintMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Submodule.subtype_apply, LinearMap.fst_apply]

/-- Isotropy gives exactly the symmetry required by the extension lemma. -/
theorem constraintMap_symmetric (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric)
    (V : Submodule ℝ (E × E)) (hV : IsIsotropic omega V) (htrans : Disjoint Q.graph V) :
    ∀ y z : constraintSpace Q V, inner ℝ (constraintMap Q V htrans y) (z : E) =
      inner ℝ (y : E) (constraintMap Q V htrans z) := by
  intro y z
  obtain ⟨v, rfl⟩ := (constraintEquiv Q V htrans).surjective y
  obtain ⟨w, rfl⟩ := (constraintEquiv Q V htrans).surjective z
  rw [constraintMap_apply_equiv, constraintMap_apply_equiv, coe_constraintEquiv, coe_constraintEquiv]
  have hz : omega (v : E × E) (w : E × E) = 0 := hV w.property _ v.property
  have he := (omega_shear Q hQ (v : E × E) (w : E × E)).trans hz
  change 2 * Real.pi * (inner ℝ (v : E × E).1 (residual Q (w : E × E)) -
    inner ℝ (residual Q (v : E × E)) (w : E × E).1) = 0 at he
  have hk : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hi := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk)
  rw [constraintReading_apply, constraintReading_apply, real_inner_smul_right, real_inner_smul_left, hi]

/-- Containment of the whole prescribed data space is exactly the restriction equation. -/
theorem le_normalization_iff (Q M : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E))
    (htrans : Disjoint Q.graph V) :
    V ≤ normalization Q M ↔ ∀ y : constraintSpace Q V, M (y : E) = constraintMap Q V htrans y := by
  constructor
  · intro h y
    obtain ⟨v, rfl⟩ := (constraintEquiv Q V htrans).surjective y
    have hv := (mem_normalization Q M (v : E × E)).mp (h v.property)
    rw [constraintMap_apply_equiv, coe_constraintEquiv, constraintReading_apply, map_smul]
    exact hv.symm
  · intro h v hv
    have he := h (constraintEquiv Q V htrans ⟨v, hv⟩)
    rw [constraintMap_apply_equiv, coe_constraintEquiv, constraintReading_apply, map_smul] at he
    exact (mem_normalization Q M v).mpr he.symm

theorem finrank_constraintSpace (Q : E →ₗ[ℝ] E) (V : Submodule ℝ (E × E))
    (htrans : Disjoint Q.graph V) :
    Module.finrank ℝ (constraintSpace Q V) = Module.finrank ℝ V :=
  (constraintEquiv Q V htrans).finrank_eq.symm

section Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual affine parameter space of normalizations containing `V`. -/
def parameters (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I)) (htrans : Disjoint Q.graph V) :
    AffineSubspace ℝ (Matrix I I ℝ) :=
  matrixExtensions (constraintSpace Q V) (constraintMap Q V htrans)

theorem parameters_nonempty (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I)) (htrans : Disjoint Q.graph V) :
    (parameters Q V htrans : Set (Matrix I I ℝ)).Nonempty :=
  matrixExtensions_nonempty _ _

theorem mem_parameters (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (hQ : Q.IsSymmetric)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hV : IsIsotropic omega V) (htrans : Disjoint Q.graph V) (M : Matrix I I ℝ) :
    M ∈ parameters Q V htrans ↔ M.IsSymm ∧ V ≤ normalization Q M.toEuclideanLin := by
  rw [parameters, mem_matrixExtensions _ _ (constraintMap_symmetric Q hQ V hV htrans),
    ← le_normalization_iff Q M.toEuclideanLin V htrans]

theorem parameters_finrank_direction (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I)) (htrans : Disjoint Q.graph V) :
    Module.finrank ℝ (parameters Q V htrans).direction =
      (Fintype.card I - Module.finrank ℝ V) * (Fintype.card I - Module.finrank ℝ V + 1) / 2 := by
  rw [parameters, matrixExtensions_finrank_direction, finrank_constraintSpace Q V htrans]

/-- Every Lagrangian complement containing `V` is represented by exactly one
matrix in the constructed affine parameter space. -/
theorem constrained_dictionary
    (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (hQ : Q.IsSymmetric)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hV : IsIsotropic omega V) (htrans : Disjoint Q.graph V)
    (L : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I)) :
    (IsCompl Q.graph L ∧ IsLagrangian omega L ∧ V ≤ L) ↔
      ∃! M : Matrix I I ℝ, M ∈ parameters Q V htrans ∧ L = normalization Q M.toEuclideanLin := by
  constructor
  · rintro ⟨hc, hl, hv⟩
    obtain ⟨M, ⟨hm, he⟩, huniq⟩ := (matrix_lagrangian_dictionary Q hQ L).mp ⟨hc, hl⟩
    refine ⟨M, ⟨(mem_parameters Q hQ V hV htrans M).mpr ⟨hm, he ▸ hv⟩, he⟩, ?_⟩
    intro M' hM'
    exact huniq M' ⟨((mem_parameters Q hQ V hV htrans M').mp hM'.1).1, hM'.2⟩
  · rintro ⟨M, ⟨hm, rfl⟩, _⟩
    obtain ⟨hs, hv⟩ := (mem_parameters Q hQ V hV htrans M).mp hm
    exact ⟨normalization_isCompl Q M.toEuclideanLin,
      (normalization_isLagrangian_iff Q M.toEuclideanLin hQ).mpr
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hs)), hv⟩

/-- Nonempty affine family of all normalizations containing the prescribed
isotropic transverse space, with its exact dimension and bijective parametrization. -/
theorem normalization_affineFamily
    (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (hQ : Q.IsSymmetric)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hV : IsIsotropic omega V) (htrans : Disjoint Q.graph V) :
    ∃ A : AffineSubspace ℝ (Matrix I I ℝ), (A : Set (Matrix I I ℝ)).Nonempty ∧
      (∀ M : Matrix I I ℝ, M ∈ A ↔ M.IsSymm ∧ V ≤ normalization Q M.toEuclideanLin) ∧
      Module.finrank ℝ A.direction =
        (Fintype.card I - Module.finrank ℝ V) * (Fintype.card I - Module.finrank ℝ V + 1) / 2 ∧
      (∀ L : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I),
        (IsCompl Q.graph L ∧ IsLagrangian omega L ∧ V ≤ L) ↔
          ∃! M : Matrix I I ℝ, M ∈ A ∧ L = normalization Q M.toEuclideanLin) :=
  ⟨parameters Q V htrans, parameters_nonempty Q V htrans, mem_parameters Q hQ V hV htrans,
    parameters_finrank_direction Q V htrans, constrained_dictionary Q hQ V hV htrans⟩

/-- At full dimension the prescribed data space itself is the unique normalization.
The half-dimension theorem is reused from the weighted track's `Basic`. -/
theorem unique_normalization_of_full_dimension
    (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (hQ : Q.IsSymmetric)
    (V : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hV : IsIsotropic omega V) (htrans : Disjoint Q.graph V)
    (hdim : Module.finrank ℝ V = Fintype.card I) :
    IsCompl Q.graph V ∧ IsLagrangian omega V ∧
      ∀ L : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I),
        IsCompl Q.graph L → IsLagrangian omega L → V ≤ L → L = V := by
  have dimL (L : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
      (hL : IsLagrangian omega L) : Module.finrank ℝ L = Fintype.card I := by
    have hd := hL.two_mul_finrank omega_isSymplectic
    simp only [Module.finrank_prod, finrank_euclideanSpace] at hd
    omega
  obtain ⟨M, hM⟩ := parameters_nonempty Q V htrans
  obtain ⟨hs, hv⟩ := (mem_parameters Q hQ V hV htrans M).mp hM
  have hl := (normalization_isLagrangian_iff Q M.toEuclideanLin hQ).mpr
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hs))
  have he := Submodule.eq_of_le_of_finrank_eq hv (hdim.trans (dimL _ hl).symm)
  refine ⟨he.symm ▸ normalization_isCompl Q M.toEuclideanLin, he.symm ▸ hl, ?_⟩
  intro L _ hL hVL
  exact (Submodule.eq_of_le_of_finrank_eq hVL (hdim.trans (dimL L hL).symm)).symm

end Matrix

end SteklovLean.ConformalNormalizationFamily

/-- info: 'SteklovLean.ConformalNormalizationFamily.normalization_affineFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalizationFamily.normalization_affineFamily

/-- info: 'SteklovLean.ConformalNormalizationFamily.unique_normalization_of_full_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalizationFamily.unique_normalization_of_full_dimension
