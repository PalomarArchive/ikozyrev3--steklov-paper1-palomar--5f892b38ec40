module

public import SteklovLean.FlatCapPolarMetric

@[expose] public section

/-!
# Descent of the flat cap polar map to the true angular circle

The map from radius times `AddCircle (2π)` to the Euclidean plane collapses
exactly the zero-radius circle and is injective in the angular coordinate at
positive radius. Its further quotient at zero and attachment to the original
surface are separate constructions.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace SteklovLean.FlatCapAngularQuotient

open RegularEndGraph PolarCoverGeometry

/-- The ordinary polar map at fixed radius, descended from the real angular
cover to its genuine `2π` additive circle. -/
def polarCircle (r : ℝ) : AddCircle (2 * Real.pi) → WithLp 2 (ℝ × ℝ) :=
  (show Function.Periodic (fun θ : ℝ => polarBase r θ) (2 * Real.pi) from
    fun θ => polarBase_add_two_pi r θ).lift

@[simp] theorem polarCircle_coe (r θ : ℝ) :
    polarCircle r (θ : AddCircle (2 * Real.pi)) = polarBase r θ := by
  exact (show Function.Periodic (fun θ : ℝ => polarBase r θ)
    (2 * Real.pi) from fun θ => polarBase_add_two_pi r θ).lift_coe θ

def polarCylinderMap : ℝ × AddCircle (2 * Real.pi) → WithLp 2 (ℝ × ℝ) :=
  fun p => polarCircle p.1 p.2

theorem continuous_polarCylinderMap : Continuous polarCylinderMap := by
  rw [← (IsOpenQuotientMap.id.prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  change Continuous (fun p : ℝ × ℝ => polarBase p.1 p.2)
  exact continuous_uncurried_polarBase

theorem polarCircle_zero (θ : AddCircle (2 * Real.pi)) :
    polarCircle 0 θ = 0 := by
  induction θ using QuotientAddGroup.induction_on with | H t =>
    simp [polarCircle_coe, polarBase, polarCoord_symm_apply]

theorem polarCircle_norm {r : ℝ} (hr : 0 < r)
    (θ : AddCircle (2 * Real.pi)) : ‖polarCircle r θ‖ = r := by
  induction θ using QuotientAddGroup.induction_on with | H t =>
    rw [polarCircle_coe, norm_polarBase r t hr]

theorem polarCircle_norm_nonnegative {r : ℝ} (hr : 0 ≤ r)
    (θ : AddCircle (2 * Real.pi)) : ‖polarCircle r θ‖ = r := by
  rcases hr.eq_or_lt with hr₀ | hrpos
  · subst r
    simp [polarCircle_zero]
  · exact polarCircle_norm hrpos θ

/-- Every Euclidean plane point has a nonnegative-radius polar-circle
preimage, including the origin, whose angle is arbitrary. -/
theorem polarCylinderMap_surjective_nonnegative
    (x : WithLp 2 (ℝ × ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ θ : AddCircle (2 * Real.pi),
      polarCylinderMap (r, θ) = x := by
  refine ⟨‖x‖, norm_nonneg _, (polarLift x).2, ?_⟩
  change polarCircle ‖x‖ ((polarLift x).2 : AddCircle (2 * Real.pi)) = x
  rw [polarCircle_coe]
  exact polarMap_polarLift x

/-- At positive radius no angular fibers remain after taking the genuine
periodic quotient. -/
theorem polarCircle_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (polarCircle r) := by
  intro θ φ h
  induction θ using QuotientAddGroup.induction_on with | H t =>
    induction φ using QuotientAddGroup.induction_on with | H s =>
      rw [polarCircle_coe, polarCircle_coe] at h
      have hxy := congrArg (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) h
      change (r * Real.cos t, r * Real.sin t) =
        (r * Real.cos s, r * Real.sin s) at hxy
      have hc := mul_left_cancel₀ (ne_of_gt hr) (congrArg Prod.fst hxy)
      have hs := mul_left_cancel₀ (ne_of_gt hr) (congrArg Prod.snd hxy)
      exact Real.Angle.cos_sin_inj hc hs

/-- Exact fibers of the nonnegative-radius polar cylinder: only the whole
zero-radius circle is collapsed. -/
theorem polarCylinderMap_eq_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (θ φ : AddCircle (2 * Real.pi)) :
    polarCylinderMap (r, θ) = polarCylinderMap (s, φ) ↔
      (r = 0 ∧ s = 0) ∨ (r = s ∧ θ = φ) := by
  constructor
  · intro h
    have hrs : r = s := by
      calc
        r = ‖polarCircle r θ‖ := (polarCircle_norm_nonnegative hr θ).symm
        _ = ‖polarCircle s φ‖ := congrArg norm h
        _ = s := polarCircle_norm_nonnegative hs φ
    by_cases hr₀ : r = 0
    · exact Or.inl ⟨hr₀, hrs ▸ hr₀⟩
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr₀)
      refine Or.inr ⟨hrs, ?_⟩
      apply polarCircle_injective hrpos
      simpa [polarCylinderMap, ← hrs] using h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [polarCylinderMap, polarCircle_zero]
    · rfl

end SteklovLean.FlatCapAngularQuotient

/-- info: 'SteklovLean.FlatCapAngularQuotient.continuous_polarCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapAngularQuotient.continuous_polarCylinderMap

/-- info: 'SteklovLean.FlatCapAngularQuotient.polarCylinderMap_surjective_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapAngularQuotient.polarCylinderMap_surjective_nonnegative

/-- info: 'SteklovLean.FlatCapAngularQuotient.polarCircle_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapAngularQuotient.polarCircle_injective

/-- info: 'SteklovLean.FlatCapAngularQuotient.polarCylinderMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapAngularQuotient.polarCylinderMap_eq_iff
