module

public import SteklovLean.ConformalSymmetricDimension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

/-!
# Symmetric extension from a subspace

For a linear map `T : Y →ₗ[ℝ] E` symmetric on `Y`, construct a symmetric
extension on `E`. The space of all such extensions is an affine subspace;
its direction consists of symmetric operators vanishing on `Y`.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalSymmetricExtension

open ConformalSymmetricDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem subtype_adjoint_eq_projection (Y : Submodule ℝ E) :
    Y.subtype.adjoint = Y.orthogonalProjectionOnto.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.adjoint_inner_left]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y x).symm

@[simp] theorem subtype_adjoint_apply_coe (Y : Submodule ℝ E) (y : Y) :
    Y.subtype.adjoint (y : E) = y := by
  rw [subtype_adjoint_eq_projection]
  exact Y.orthogonalProjectionOnto_mem_subspace_eq_self y

theorem coe_subtype_adjoint (Y : Submodule ℝ E) (x : E) :
    (Y.subtype.adjoint x : E) = Y.starProjection x := by
  rw [subtype_adjoint_eq_projection]
  rfl

/-- First extend `T` by zero on the orthogonal complement. -/
def projected (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  T.comp Y.subtype.adjoint

/-- The explicit extension `T P + (T P)† - P T P`. -/
def extension (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  projected Y T + (projected Y T).adjoint -
    Y.subtype.comp (Y.subtype.adjoint.comp (projected Y T))

theorem extension_isSymmetric (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E)
    (hT : ∀ y z : Y, inner ℝ (T y) (z : E) = inner ℝ (y : E) (T z)) :
    (extension Y T).IsSymmetric := by
  have hsum : (projected Y T + (projected Y T).adjoint).IsSymmetric := by
    intro x y
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
      LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    exact add_comm _ _
  have hc : (Y.subtype.comp (Y.subtype.adjoint.comp (projected Y T))).IsSymmetric := by
    intro x y
    change inner ℝ (Y.subtype (Y.subtype.adjoint (T (Y.subtype.adjoint x)))) y =
      inner ℝ x (Y.subtype (Y.subtype.adjoint (T (Y.subtype.adjoint y))))
    calc
      _ = inner ℝ (T (Y.subtype.adjoint x)) (Y.subtype (Y.subtype.adjoint y)) := by
        rw [← Y.subtype.adjoint_inner_right, Y.subtype.adjoint_inner_left]
      _ = inner ℝ (Y.subtype (Y.subtype.adjoint x)) (T (Y.subtype.adjoint y)) := hT _ _
      _ = _ := by rw [← Y.subtype.adjoint_inner_right, Y.subtype.adjoint_inner_left]
  exact hsum.sub hc

theorem extension_agrees (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E)
    (hT : ∀ y z : Y, inner ℝ (T y) (z : E) = inner ℝ (y : E) (T z)) (y : Y) :
    extension Y T (y : E) = T y := by
  have ha : (projected Y T).adjoint (y : E) = Y.subtype (Y.subtype.adjoint (T y)) := by
    apply ext_inner_right ℝ
    intro x
    rw [LinearMap.adjoint_inner_left]
    change inner ℝ (y : E) (T (Y.subtype.adjoint x)) =
      inner ℝ (Y.subtype (Y.subtype.adjoint (T y))) x
    calc
      _ = inner ℝ (T y) (Y.subtype (Y.subtype.adjoint x)) := (hT y _).symm
      _ = _ := by rw [← Y.subtype.adjoint_inner_left, Y.subtype.adjoint_inner_right]
  change projected Y T (y : E) + (projected Y T).adjoint (y : E) -
    Y.subtype (Y.subtype.adjoint (projected Y T (y : E))) = T y
  rw [ha]
  simp only [projected, LinearMap.comp_apply, subtype_adjoint_apply_coe, add_sub_cancel_right]

/-- The possible differences of two symmetric extensions. -/
def vanishingSymmetric (Y : Submodule ℝ E) : Submodule ℝ (E →ₗ[ℝ] E) where
  carrier := {M | M.IsSymmetric ∧ ∀ y : Y, M (y : E) = 0}
  zero_mem' := ⟨LinearMap.IsSymmetric.zero, fun _ => rfl⟩
  add_mem' hM hN := ⟨hM.1.add hN.1, fun y => by simp [hM.2 y, hN.2 y]⟩
  smul_mem' r M hM := ⟨hM.1.smul (by simp), fun y => by simp [hM.2 y]⟩

/-- The affine space with the explicit extension as base point. -/
def extensions (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E) : AffineSubspace ℝ (E →ₗ[ℝ] E) :=
  AffineSubspace.mk' (extension Y T) (vanishingSymmetric Y)

theorem extensions_nonempty (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E) :
    (extensions Y T : Set (E →ₗ[ℝ] E)).Nonempty :=
  AffineSubspace.mk'_nonempty _ _

/-- This affine subspace consists exactly of the symmetric extensions, not a
subfamily chosen in advance. -/
theorem mem_extensions (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E)
    (hT : ∀ y z : Y, inner ℝ (T y) (z : E) = inner ℝ (y : E) (T z))
    (M : E →ₗ[ℝ] E) :
    M ∈ extensions Y T ↔ M.IsSymmetric ∧ ∀ y : Y, M (y : E) = T y := by
  change ((M - extension Y T).IsSymmetric ∧ ∀ y : Y, (M - extension Y T) (y : E) = 0) ↔ _
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨?_, fun y => ?_⟩
    · simpa only [sub_add_cancel] using hs.add (extension_isSymmetric Y T hT)
    · have h := he y
      rw [LinearMap.sub_apply, extension_agrees Y T hT] at h
      exact sub_eq_zero.mp h
  · rintro ⟨hs, he⟩
    refine ⟨hs.sub (extension_isSymmetric Y T hT), fun y => ?_⟩
    rw [LinearMap.sub_apply, extension_agrees Y T hT, he y, sub_self]

theorem extensions_direction (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E) :
    (extensions Y T).direction = vanishingSymmetric Y :=
  AffineSubspace.direction_mk' _ _

omit [FiniteDimensional ℝ E] in
/-- A symmetric map killing `Y` takes all its values in `Yᗮ`. -/
theorem range_mem_orthogonal (Y : Submodule ℝ E) (M : vanishingSymmetric Y) (x : E) :
    M.val x ∈ Yᗮ := by
  apply (Y.mem_orthogonal _).mpr
  intro y hy
  rw [← M.property.1 y x, M.property.2 ⟨y, hy⟩, inner_zero_left]

/-- Restrict a difference operator to the free orthogonal block. -/
def restrictOrthogonal (Y : Submodule ℝ E) :
    vanishingSymmetric Y →ₗ[ℝ] symmetricMaps Yᗮ where
  toFun M := ⟨(M.val.comp Yᗮ.subtype).codRestrict Yᗮ (fun x => range_mem_orthogonal Y M x), by
    intro x y
    change inner ℝ (M.val (x : E)) (y : E) = inner ℝ (x : E) (M.val (y : E))
    exact M.property.1 _ _⟩
  map_add' M N := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  map_smul' r M := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

theorem orthogonal_subtype_adjoint_eq_zero (Y : Submodule ℝ E) (y : Y) :
    Yᗮ.subtype.adjoint (y : E) = 0 := by
  rw [subtype_adjoint_eq_projection]
  exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero y.property

/-- Extend the free symmetric block by zero on `Y`. -/
def liftOrthogonal (Y : Submodule ℝ E) :
    symmetricMaps Yᗮ →ₗ[ℝ] vanishingSymmetric Y where
  toFun M := ⟨Yᗮ.subtype.comp (M.val.comp Yᗮ.subtype.adjoint),
    ⟨by simpa only [LinearMap.comp_assoc] using M.property.conj_adjoint Yᗮ.subtype,
      fun y => by simp only [LinearMap.comp_apply, orthogonal_subtype_adjoint_eq_zero,
        map_zero]⟩⟩
  map_add' M N := by
    apply Subtype.ext
    ext x
    simp
  map_smul' r M := by
    apply Subtype.ext
    ext x
    simp

theorem restrict_lift (Y : Submodule ℝ E) (M : symmetricMaps Yᗮ) :
    restrictOrthogonal Y (liftOrthogonal Y M) = M := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (M.val (Yᗮ.subtype.adjoint (x : E)) : E) = (M.val x : E)
  rw [subtype_adjoint_apply_coe]

theorem lift_restrict (Y : Submodule ℝ E) (M : vanishingSymmetric Y) :
    liftOrthogonal Y (restrictOrthogonal Y M) = M := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change M.val (Yᗮ.subtype.adjoint x : E) = M.val x
  rw [coe_subtype_adjoint, Submodule.starProjection_orthogonal_val, map_sub]
  have hz := M.property.2 ⟨Y.starProjection x, Y.starProjection_apply_mem x⟩
  simp only [hz, sub_zero]

/-- All free parameters, with both inverse identities proved. -/
def directionEquiv (Y : Submodule ℝ E) : vanishingSymmetric Y ≃ₗ[ℝ] symmetricMaps Yᗮ where
  toFun := restrictOrthogonal Y
  invFun := liftOrthogonal Y
  left_inv := lift_restrict Y
  right_inv := restrict_lift Y
  map_add' := (restrictOrthogonal Y).map_add
  map_smul' := (restrictOrthogonal Y).map_smul

theorem finrank_vanishingSymmetric (Y : Submodule ℝ E) :
    Module.finrank ℝ (vanishingSymmetric Y) =
      (Module.finrank ℝ E - Module.finrank ℝ Y) *
        (Module.finrank ℝ E - Module.finrank ℝ Y + 1) / 2 := by
  rw [(directionEquiv Y).finrank_eq, finrank_symmetricMaps]
  have hd := Y.finrank_add_finrank_orthogonal
  have he : Module.finrank ℝ Yᗮ = Module.finrank ℝ E - Module.finrank ℝ Y := by omega
  rw [he]

theorem extensions_finrank_direction (Y : Submodule ℝ E) (T : Y →ₗ[ℝ] E) :
    Module.finrank ℝ (extensions Y T).direction =
      (Module.finrank ℝ E - Module.finrank ℝ Y) *
        (Module.finrank ℝ E - Module.finrank ℝ Y + 1) / 2 := by
  rw [extensions_direction, finrank_vanishingSymmetric]

end SteklovLean.ConformalSymmetricExtension

/-- info: 'SteklovLean.ConformalSymmetricExtension.extension_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSymmetricExtension.extension_isSymmetric

/-- info: 'SteklovLean.ConformalSymmetricExtension.mem_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSymmetricExtension.mem_extensions

/-- info: 'SteklovLean.ConformalSymmetricExtension.extensions_finrank_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSymmetricExtension.extensions_finrank_direction
