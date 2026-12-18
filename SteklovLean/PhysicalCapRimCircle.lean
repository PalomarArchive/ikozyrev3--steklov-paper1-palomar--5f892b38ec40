module

public import SteklovLean.PhysicalBoundaryCapPushout

@[expose] public section

/-! # The actual Cartesian cap rim as a periodic polar circle -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.PhysicalCapRimCircle
open PhysicalBoundaryCapPushout FlatCapAngularQuotient

/-- The polar map identifies the angular quotient with the actual Cartesian
rim, at every positive radius. -/
def rimHomeomorph (R : ℝ) (hR : 0 < R) :
    AddCircle (2 * Real.pi) ≃ₜ CapRim R := by
  let f : AddCircle (2 * Real.pi) → CapRim R := fun θ =>
    ⟨polarCircle R θ, by
      rw [Metric.mem_sphere, dist_zero_right, polarCircle_norm hR]⟩
  have hc : Continuous f :=
    (continuous_polarCylinderMap.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hi : Function.Injective f := fun x y h =>
    polarCircle_injective hR (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨r, hr, θ, he⟩ := polarCylinderMap_surjective_nonnegative x.val
    have hn : r = R := by
      have hh := polarCircle_norm_nonnegative hr θ
      change polarCircle r θ = x.val at he
      rw [he] at hh
      exact hh.symm.trans (by simpa only [Metric.mem_sphere, dist_zero_right] using x.property)
    subst r
    exact ⟨θ, Subtype.ext he⟩
  exact (isHomeomorph_iff_continuous_bijective.mpr ⟨hc, hi, hs⟩).homeomorph f

@[simp] theorem rimHomeomorph_apply (R : ℝ) (hR : 0 < R)
    (θ : AddCircle (2 * Real.pi)) :
    (rimHomeomorph R hR θ).val = polarCircle R θ := rfl

/-- Arbitrary positive periods can be used for the same physical rim. -/
def periodRimHomeomorph (T R : ℝ) (hT : 0 < T) (hR : 0 < R) :
    AddCircle T ≃ₜ CapRim R :=
  (AddCircle.homeomorphAddCircle T (2 * Real.pi) (ne_of_gt hT)
    (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))).trans (rimHomeomorph R hR)
/-- This is the same angular normalization used by the metric collar. -/
theorem periodRimHomeomorph_scaled (T R : ℝ) (hT : 0 < T) (hR : 0 < R)
    (θ : ℝ) :
    (periodRimHomeomorph T R hT hR
      ((T / (2 * Real.pi) * θ : ℝ) : AddCircle T)).val =
      RegularEndGraph.polarBase R θ := by
  unfold periodRimHomeomorph
  rw [Homeomorph.trans_apply, AddCircle.homeomorphAddCircle_apply_mk,
    rimHomeomorph_apply, polarCircle_coe]
  congr 1
  field_simp

/-- Turn ANY selected original component parametrization into its rim map.
This permits the very same circle to be retained in the metric collar. -/
def rimOfCircle {Y : Type*} [TopologicalSpace Y] (T R : ℝ)
    (hT : 0 < T) (hR : 0 < R) (H : AddCircle T ≃ₜ Y) : Y ≃ₜ CapRim R :=
  H.symm.trans (periodRimHomeomorph T R hT hR)

theorem rimOfCircle_scaled {Y : Type*} [TopologicalSpace Y] (T R : ℝ)
    (hT : 0 < T) (hR : 0 < R) (H : AddCircle T ≃ₜ Y) (θ : ℝ) :
    (rimOfCircle T R hT hR H
      (H ((T / (2 * Real.pi) * θ : ℝ) : AddCircle T))).val =
      RegularEndGraph.polarBase R θ := by
  simpa only [rimOfCircle, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using
    periodRimHomeomorph_scaled T R hT hR θ

end SteklovLean.PhysicalCapRimCircle

/-- info: 'SteklovLean.PhysicalCapRimCircle.rimHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapRimCircle.rimHomeomorph

/-- info: 'SteklovLean.PhysicalCapRimCircle.rimOfCircle_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapRimCircle.rimOfCircle_scaled
