module

public import SteklovLean.ConformalReflectedConnection

@[expose] public section

/-! Exact affine inverse of reflected coordinates for an arbitrary source basis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Module
namespace SteklovLean.ConformalReflectedLinearInverse
open ProductHalfPlaneC1Splice ConformalSourceMetricExtension
local instance : NormedAddCommGroup Plane := inferInstance
local instance : NormedSpace ℝ Plane := inferInstance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : Basis (Fin 2) ℝ E)

def inverseLinear : E →L[ℝ] Plane :=
  (-(b.coord 0).toContinuousLinearMap).prod (b.coord 1).toContinuousLinearMap

theorem inverseLinear_apply (v : E) :
    inverseLinear b v = (-(b.repr v) 0, (b.repr v) 1) := rfl

theorem inverse_reflected (v : Plane) :
    inverseLinear b (reflectedLinear b v) = v := by
  rw [inverseLinear_apply, reflectedLinear_apply]
  ext <;> simp [reflectedVector, map_add, map_smul]

theorem reflected_inverse (v : E) :
    reflectedLinear b (inverseLinear b v) = v := by
  obtain ⟨w, rfl⟩ := ConformalReflectedConnection.reflectedLinear_surjective b v
  rw [inverse_reflected]

def inversePoint (z y : E) : Plane := inverseLinear b (y-z)

theorem point_inverse (z y : E) : reflectedPoint b z (inversePoint b z y) = y := by
  have h : ∀ v : Plane, reflectedPoint b z v = z + reflectedLinear b v := by
    intro v
    simp [reflectedPoint, reflectedLinear_apply, reflectedVector, sub_eq_add_neg, add_assoc]
  rw [h, inversePoint, reflected_inverse]
  abel

theorem inverse_point (z : E) (p : Plane) : inversePoint b z (reflectedPoint b z p) = p := by
  have h : reflectedPoint b z p - z = reflectedLinear b p := by
    rw [reflectedLinear_apply]
    simp only [reflectedPoint, reflectedVector, neg_smul]
    abel
  rw [inversePoint, h, inverse_reflected]

theorem inversePoint_hasFDerivAt (z y : E) :
    HasFDerivAt (inversePoint b z) (inverseLinear b) y := by
  change HasFDerivAt (fun x : E => inverseLinear b (x-z)) (inverseLinear b) y
  simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using (inverseLinear b).hasFDerivAt.comp y
    ((hasFDerivAt_id y).sub_const z)

end SteklovLean.ConformalReflectedLinearInverse

/-- info: 'SteklovLean.ConformalReflectedLinearInverse.inverse_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedLinearInverse.inverse_reflected

/-- info: 'SteklovLean.ConformalReflectedLinearInverse.reflected_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedLinearInverse.reflected_inverse

/-- info: 'SteklovLean.ConformalReflectedLinearInverse.point_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedLinearInverse.point_inverse

/-- info: 'SteklovLean.ConformalReflectedLinearInverse.inverse_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedLinearInverse.inverse_point

/-- info: 'SteklovLean.ConformalReflectedLinearInverse.inversePoint_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedLinearInverse.inversePoint_hasFDerivAt
