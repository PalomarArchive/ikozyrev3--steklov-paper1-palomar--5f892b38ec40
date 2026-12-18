module

public import SteklovLean.HalfSpaceFiniteReflectionCoefficients
public import SteklovLean.HalfSpaceW22SeamClosure

@[expose] public section

/-!
# Finite-order `L²` reflection of half-space jet slots

The Vandermonde coefficients are combined with the proved normal-rescaling
change of variables.  Every upper-half-plane `L²` jet slot therefore has a
full-plane reflected representative, with the multiplier appropriate to its
normal derivative multiplicity.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SteklovLean.HalfSpaceFiniteReflectionExtension

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionCoefficients

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- Lower-half-plane branch for a jet slot with `order` normal indices. -/
def reflectedLower (n order : ℕ) (q : CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  ∑ l : Fin (n + 1),
    coefficient n l * (node n l) ^ order * q (normalRescale (scale n l) x)

theorem memLp_reflectedLower (n order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 ν) :
    MemLp (reflectedLower n order q) 2
      (volume.restrict openLowerHalfPlane) := by
  unfold reflectedLower
  apply memLp_finsetSum
  intro l _
  exact (memLp_comp_normalRescale_restrict_openLower (scale_pos n l) hq).const_mul
    (coefficient n l * (node n l) ^ order)

/-- Finite normal reflection preserves compact support on the lower branch.
This is useful when a localized boundary jet is fed back into the global
weak-state recursion. -/
theorem reflectedLower_hasCompactSupport (n order : ℕ)
    {q : CoordinatePlane → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (reflectedLower n order q) := by
  classical
  let F : Fin (n + 1) → CoordinatePlane → ℝ := fun l x ↦
    coefficient n l * (node n l) ^ order * q (normalRescale (scale n l) x)
  have hF (l : Fin (n + 1)) : HasCompactSupport (F l) := by
    have hcomp : HasCompactSupport (q ∘ normalRescale (scale n l)) := by
      convert hq.comp_homeomorph
        (normalRescaleContinuousLinearEquiv (scale n l)
          (scale_pos n l).ne').toHomeomorph using 1
      funext x
      rfl
    exact hcomp.mul_left
  have hsum : HasCompactSupport (∑ l ∈ Finset.univ, F l) :=
    HasCompactSupport.finset_sum fun l _ ↦ hF l
  change HasCompactSupport (fun x ↦ ∑ l : Fin (n + 1),
    coefficient n l * (node n l) ^ order * q (normalRescale (scale n l) x))
  convert hsum using 1
  funext x
  simp only [F, Finset.sum_apply]

/-- Full-plane reflected representative of one jet slot. -/
def reflectedExtension (n order : ℕ) (q : CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  if 0 ≤ x 0 then q x else reflectedLower n order q x

theorem memLp_reflectedExtension (n order : ℕ)
    {q : CoordinatePlane → ℝ} (hq : MemLp q 2 ν) :
    MemLp (reflectedExtension n order q) 2 volume := by
  classical
  change MemLp (upperHalfPlane.piecewise q (reflectedLower n order q)) 2 volume
  apply MemLp.piecewise measurableSet_upperHalfPlane.nullMeasurableSet hq
  have hcompl : upperHalfPlaneᶜ = openLowerHalfPlane := by
    ext x
    simp [upperHalfPlane, openLowerHalfPlane]
  rw [hcompl]
  exact memLp_reflectedLower n order hq

/-- The full finite reflection of a compactly supported slot is still
compactly supported. -/
theorem reflectedExtension_hasCompactSupport (n order : ℕ)
    {q : CoordinatePlane → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (reflectedExtension n order q) := by
  let K := tsupport q ∪ tsupport (reflectedLower n order q)
  have hl := reflectedLower_hasCompactSupport n order hq
  apply HasCompactSupport.intro (hq.union hl)
  intro x hx
  have hq0 : q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inl h))
  have hl0 : reflectedLower n order q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr h))
  simp [reflectedExtension, hq0, hl0]

@[simp] theorem reflectedExtension_of_mem_upper (n order : ℕ)
    (q : CoordinatePlane → ℝ) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    reflectedExtension n order q x = q x := by
  simp only [upperHalfPlane, Set.mem_ofPred_eq] at hx
  simp [reflectedExtension, hx]

/-- The coefficient multiplying an order-`m` normal trace sums to one for
every `m ≤ n`.  This is the exact seam compatibility used by the future weak
derivative closure. -/
theorem seam_moment (n : ℕ) (m : Fin (n + 1)) :
    ∑ l : Fin (n + 1), coefficient n l * (-(scale n l)⁻¹) ^ (m : ℕ) = 1 := by
  simpa only [neg_scale_inv] using coefficient_moment n m

theorem seam_moment_of_le (n m : ℕ) (hm : m ≤ n) :
    ∑ l : Fin (n + 1), coefficient n l * (-(scale n l)⁻¹) ^ m = 1 := by
  simpa only [neg_scale_inv] using coefficient_moment_of_le n m hm

end SteklovLean.HalfSpaceFiniteReflectionExtension

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionExtension.memLp_reflectedExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionExtension.memLp_reflectedExtension

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionExtension.reflectedExtension_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionExtension.reflectedExtension_hasCompactSupport

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionExtension.seam_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionExtension.seam_moment

end AxiomCheck
