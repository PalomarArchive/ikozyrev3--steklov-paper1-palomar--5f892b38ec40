module

public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-! # Bounded physical lifts extend from a dense linear subspace -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology
namespace SteklovLean.DenseBoundedPhysicalLift

/-- Injectivity of the physical inclusion makes the lifts on a dense
submodule linear. The uniform estimate then constructs a strong continuous
extension into the complete target, retaining the exact physical operator. -/
theorem exists_unique_lift
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : Y →L[ℝ] Z) (hJ : Injective J) (K : X →L[ℝ] Z)
    (S : Submodule ℝ X) (hS : Dense (S : Set X)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x : S, ∃ y : Y, J y = K x ∧ ‖y‖^2 ≤ B * ‖(x : X)‖^2) :
    ∃! T : X →L[ℝ] Y, J.comp T = K ∧ ∀ x, ‖T x‖^2 ≤ B * ‖x‖^2 := by
  choose v hv hsize using h
  let L : S →ₗ[ℝ] Y := {
    toFun := v
    map_add' := fun x y ↦ hJ (by simp only [hv, map_add, Submodule.coe_add])
    map_smul' := fun c x ↦ hJ (by simp only [hv, map_smul, RingHom.id_apply, Submodule.coe_smul]) }
  have hn (x : S) : ‖L x‖ ≤ Real.sqrt B * ‖S.subtype x‖ := by
    have he := Real.sqrt_le_sqrt (hsize x)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _)] at he
    exact he
  have hd : DenseRange S.subtype := hS.denseRange_val
  let T : X →L[ℝ] Y := L.extendOfNorm S.subtype
  have hread (x : S) : T (x : X) = v x :=
    LinearMap.extendOfNorm_eq hd ⟨Real.sqrt B, hn⟩ x
  have hphys (x : X) : J (T x) = K x := by
    refine hd.induction ?_ (isClosed_eq (J.continuous.comp T.continuous) K.continuous) x
    rintro z ⟨y, rfl⟩
    change J (T (y : X)) = K (y : X)
    rw [hread, hv]
  refine ⟨T, ⟨ContinuousLinearMap.ext hphys, ?_⟩, ?_⟩
  · intro x
    have he := pow_le_pow_left₀ (norm_nonneg _)
      (LinearMap.norm_extendOfNorm_apply_le hd (Real.sqrt B) hn x) 2
    simpa only [mul_pow, Real.sq_sqrt hB] using he
  · intro U hU
    apply ContinuousLinearMap.ext
    intro x
    apply hJ
    have hu := DFunLike.congr_fun hU.1 x
    exact hu.trans (hphys x).symm

end SteklovLean.DenseBoundedPhysicalLift

/-- info: 'SteklovLean.DenseBoundedPhysicalLift.exists_unique_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseBoundedPhysicalLift.exists_unique_lift
