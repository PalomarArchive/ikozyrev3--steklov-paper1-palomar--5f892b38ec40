module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

/-! # Rigidity of real coordinates with unit absolute derivative

On a connected open real set, a continuously differentiable function with
absolute derivative one is a translation or a reflected translation.
The sign is obtained from connectedness; it is not assumed globally on a
possibly disconnected domain. The resulting global isometry is constructed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.RealUnitDerivativeRigidity

/-- A concrete global real isometry with slope plus or minus one. -/
def rigidEquiv (a b : ℝ) (ha : a = 1 ∨ a = -1) : ℝ ≃ᵢ ℝ where
  toFun x := a*x+b
  invFun y := a*(y-b)
  left_inv x := by rcases ha with rfl | rfl <;> ring
  right_inv y := by rcases ha with rfl | rfl <;> ring
  isometry_toFun := isometry_iff_dist_eq.mpr (by
    intro x y
    rcases ha with rfl | rfl
    · simp [Real.dist_eq]
    · rw [Real.dist_eq,Real.dist_eq]
      have h : -1*x+b-(-1*y+b)=-(x-y) := by ring
      rw [h,abs_neg])

/-- The continuous derivative takes values in a discrete two-point set.
Connectedness fixes its sign, then the mean value theorem gives an affine map. -/
theorem exists_affine_of_abs_deriv_eq_one {f : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : IsPreconnected S) (hf : ContDiffOn ℝ 1 f S)
    (habs : ∀ x ∈ S, |deriv f x|=1) :
    ∃ a b : ℝ, (a=1 ∨ a = -1) ∧ EqOn f (fun x ↦ a*x+b) S := by
  have hder : ContinuousOn (deriv f) S :=
    hf.continuousOn_deriv_of_isOpen hS (by norm_num)
  have hmap : MapsTo (deriv f) S ({1,-1} : Set ℝ) := by
    intro x hx
    have h : deriv f x=1 ∨ deriv f x = -1 := abs_eq_abs.mp (by simpa using habs x hx)
    simpa only [mem_insert_iff,mem_singleton_iff] using h
  obtain ⟨a,ha,hconst⟩ := hconn.eqOn_const_of_mapsTo
    (Set.toFinite ({1,-1} : Set ℝ)).isDiscrete hder hmap ⟨1,by simp⟩
  have hlin (x : ℝ) : HasDerivAt (fun y : ℝ ↦ a*y) a x := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id x).const_mul a
  have heq : EqOn (deriv f) (deriv (fun y : ℝ ↦ a*y)) S := by
    intro x hx
    exact (hconst hx).trans (hlin x).deriv.symm
  obtain ⟨b,hb⟩ := hS.exists_eq_add_of_deriv_eq hconn
    (hf.differentiableOn (by norm_num))
    (fun x _ ↦ (hlin x).differentiableAt.differentiableWithinAt) heq
  exact ⟨a,b,by simpa only [mem_insert_iff,mem_singleton_iff] using ha,hb⟩

/-- The actual transition on a connected open piece extends to a global isometry. -/
theorem exists_isometryEquiv_of_abs_deriv_eq_one {f : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : IsPreconnected S) (hf : ContDiffOn ℝ 1 f S)
    (habs : ∀ x ∈ S, |deriv f x|=1) :
    ∃ F : ℝ ≃ᵢ ℝ, EqOn f F S := by
  obtain ⟨a,b,ha,h⟩ := exists_affine_of_abs_deriv_eq_one hS hconn hf habs
  exact ⟨rigidEquiv a b ha,h⟩

/-- No connectedness assumption on the whole domain: restrict to its ACTUAL
connected component, which is an open neighborhood in the real line. -/
theorem exists_local_isometryEquiv {f : ℝ → ℝ} {D : Set ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (habs : ∀ x ∈ D, |deriv f x|=1) {x : ℝ} (hx : x ∈ D) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      ∃ F : ℝ ≃ᵢ ℝ, EqOn f F U := by
  let U := connectedComponentIn D x
  have hsub : U ⊆ D := connectedComponentIn_subset _ _
  obtain ⟨F,hF⟩ := exists_isometryEquiv_of_abs_deriv_eq_one
    hD.connectedComponentIn isPreconnected_connectedComponentIn (hf.mono hsub)
    (fun t ht ↦ habs t (hsub ht))
  exact ⟨U,hD.connectedComponentIn,mem_connectedComponentIn hx,hsub,F,hF⟩

/-- Affine transition germs have unique coefficients, obtained from the actual
derivative and value at the base point. -/
theorem affine_coefficients_unique {a b a' b' x : ℝ}
    (he : (fun t : ℝ ↦ a*t+b) =ᶠ[𝓝 x] (fun t : ℝ ↦ a'*t+b')) :
    a=a' ∧ b=b' := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a*t+b) a x := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 : HasDerivAt (fun t : ℝ ↦ a'*t+b') a' x := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id x).const_mul a').add_const b'
  have ha : a=a' := by rw [←h1.deriv,←h2.deriv]; exact he.deriv_eq
  exact ⟨ha,by have hv := he.eq_of_nhds; rw [ha] at hv; linarith⟩

end SteklovLean.RealUnitDerivativeRigidity

/-- info: 'SteklovLean.RealUnitDerivativeRigidity.exists_affine_of_abs_deriv_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealUnitDerivativeRigidity.exists_affine_of_abs_deriv_eq_one

/-- info: 'SteklovLean.RealUnitDerivativeRigidity.exists_isometryEquiv_of_abs_deriv_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealUnitDerivativeRigidity.exists_isometryEquiv_of_abs_deriv_eq_one

/-- info: 'SteklovLean.RealUnitDerivativeRigidity.exists_local_isometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealUnitDerivativeRigidity.exists_local_isometryEquiv

/-- info: 'SteklovLean.RealUnitDerivativeRigidity.affine_coefficients_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RealUnitDerivativeRigidity.affine_coefficients_unique
