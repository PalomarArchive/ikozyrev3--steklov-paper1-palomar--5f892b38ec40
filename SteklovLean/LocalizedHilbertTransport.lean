module

public import SteklovLean.LocalizedHilbertGraph
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-! # Isometric transport of genuine local Sobolev compatibility

Only the physical L² class changes. The prescribed local data and synthesis
stay fixed, so the regularity condition is independent of any operator.
-/
noncomputable section
set_option autoImplicit false
open Function Set
namespace SteklovLean.LocalizedHilbertTransport
variable {X X' G Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (U : X ≃ₗᵢ[ℝ] X') (L : X →L[ℝ] Y) (J : G →L[ℝ] Y)

/-- Localization of the transported physical field, before any PDE is used. -/
def localize : X' →L[ℝ] Y :=
  L.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Transfer of a compatible field preserves its exact local data. -/
def forward : LocalizedHilbertGraph.graph L J →L[ℝ]
    LocalizedHilbertGraph.graph (localize U L) J :=
  LocalizedHilbertGraph.lift (localize U L) J
    (U.toContinuousLinearEquiv.toContinuousLinearMap.comp (LocalizedHilbertGraph.physical L J))
    (LocalizedHilbertGraph.localData L J) (fun v ↦ by
      change L (U.symm (U (LocalizedHilbertGraph.physical L J v))) = _
      rw [U.symm_apply_apply]
      exact LocalizedHilbertGraph.compatible L J v)

/-- The inverse changes only the physical coordinate. -/
def backward : LocalizedHilbertGraph.graph (localize U L) J →L[ℝ]
    LocalizedHilbertGraph.graph L J :=
  LocalizedHilbertGraph.lift L J
    (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (LocalizedHilbertGraph.physical (localize U L) J))
    (LocalizedHilbertGraph.localData (localize U L) J)
    (fun v ↦ LocalizedHilbertGraph.compatible (localize U L) J v)

@[simp] theorem physical_forward (v : LocalizedHilbertGraph.graph L J) :
    LocalizedHilbertGraph.physical (localize U L) J (forward U L J v) =
      U (LocalizedHilbertGraph.physical L J v) := rfl

@[simp] theorem localData_forward (v : LocalizedHilbertGraph.graph L J) :
    LocalizedHilbertGraph.localData (localize U L) J (forward U L J v) =
      LocalizedHilbertGraph.localData L J v := rfl

/-- The quadratic Sobolev norm, not just the physical L² norm, is preserved. -/
theorem norm_forward (v : LocalizedHilbertGraph.graph L J) :
    ‖forward U L J v‖ = ‖v‖ := by
  have h := LocalizedHilbertGraph.norm_sq (localize U L) J (forward U L J v)
  rw [physical_forward, localData_forward, U.norm_map,
    ← LocalizedHilbertGraph.norm_sq L J v] at h
  nlinarith [norm_nonneg (forward U L J v), norm_nonneg v]

/-- Exact equivalence of the independently defined compatibility spaces. -/
def equiv : LocalizedHilbertGraph.graph L J ≃ₗᵢ[ℝ]
    LocalizedHilbertGraph.graph (localize U L) J :=
  { (forward U L J).toLinearMap with
    invFun := backward U L J
    left_inv := fun v ↦ by
      apply Subtype.ext
      apply (WithLp.equiv 2 (X × G)).injective
      exact Prod.ext (U.symm_apply_apply _) rfl
    right_inv := fun v ↦ by
      apply Subtype.ext
      apply (WithLp.equiv 2 (X' × G)).injective
      exact Prod.ext (U.apply_symm_apply _) rfl
    norm_map' := norm_forward U L J }

/-- Regularity membership is unchanged under the physical isometry. -/
theorem mem_range_physical_iff (x : X') :
    x ∈ range (LocalizedHilbertGraph.physical (localize U L) J) ↔
      U.symm x ∈ range (LocalizedHilbertGraph.physical L J) := by
  rw [LocalizedHilbertGraph.mem_range_physical,
    LocalizedHilbertGraph.mem_range_physical]
  rfl

/-- Bounded reconstruction transfers along with the localization. -/
theorem reconstruction (R : Y →L[ℝ] X)
    (hR : R.comp L = ContinuousLinearMap.id ℝ X) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap.comp R).comp (localize U L) =
      ContinuousLinearMap.id ℝ X' := by
  ext x
  have h := DFunLike.congr_fun hR (U.symm x)
  change R (L (U.symm x)) = U.symm x at h
  change U (R (L (U.symm x))) = x
  rw [h, U.apply_symm_apply]

end SteklovLean.LocalizedHilbertTransport

/-- info: 'SteklovLean.LocalizedHilbertTransport.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalizedHilbertTransport.equiv
